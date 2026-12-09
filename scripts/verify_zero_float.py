"""Zero-float symbolic verification suite for:
Sylvester's Outer Automorphism, Cl_10 Spinor Bounds, and the Failure of
Real-Orthogonal Minor Convexity for U(n) (n >= 6).

Every theorem is verified in exact arithmetic over Z, Q, Z[i], and Z[omega]
(zero floating-point operations; AST-audited).
"""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
from typing import Dict, List, Tuple

import sympy as sp

I = sp.I
OMEGA = sp.Rational(-1, 2) + sp.sqrt(3) * I / 2
OMEGA_BAR = sp.Rational(-1, 2) - sp.sqrt(3) * I / 2

# Tao's 6x6 complex Hadamard exponent matrix E (Tao 2004; Gillespie-O Cathain-Praeger 2018)
TAO_E: Tuple[Tuple[int, ...], ...] = (
    (0, 0, 0, 0, 0, 0),
    (0, 0, 1, 1, 2, 2),
    (0, 1, 0, 2, 2, 1),
    (0, 1, 2, 0, 1, 2),
    (0, 2, 2, 1, 0, 1),
    (0, 2, 1, 2, 1, 0),
)

PAIRS6: List[Tuple[int, int]] = list(itertools.combinations(range(6), 2))
PAIR6_IDX: Dict[Tuple[int, int], int] = {p: i for i, p in enumerate(PAIRS6)}
TRIPLES6: List[Tuple[int, int, int]] = list(itertools.combinations(range(6), 3))
BISECTIONS0: List[Tuple[int, int, int]] = [t for t in TRIPLES6 if 0 in t]


def comp3(t: Tuple[int, int, int]) -> Tuple[int, int, int]:
    return tuple(x for x in range(6) if x not in t)


def omega_pow(k: int) -> sp.Expr:
    k_mod = k % 3
    if k_mod == 0:
        return sp.Integer(1)
    if k_mod == 1:
        return OMEGA
    return OMEGA_BAR


def build_tao_S6() -> sp.Matrix:
    return sp.Matrix(
        6, 6, lambda r, c: omega_pow(TAO_E[r][c])
    ) / sp.sqrt(6)


def exact_mod_sq(z: sp.Expr) -> sp.Expr:
    return sp.expand(z * sp.conjugate(z))


def verify_tao_S6_and_sylvester() -> Tuple[sp.Matrix, List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]]]:
    """Verify unitarity of S_6, exact 2x2 and 3x3 squared minor spectra,
    Sylvester polarity bijection Phi, and bisection involution tau."""
    S6 = build_tao_S6()
    # 1. Exact unitarity S6^* S6 = I_6
    gram = sp.expand(S6.H * S6)
    assert gram == sp.eye(6), f"S6 not unitary: {gram}"

    # 2. Exact 1x1 squared entries = 1/6
    for r in range(6):
        for c in range(6):
            assert exact_mod_sq(S6[r, c]) == sp.Rational(1, 6)

    # 3. Exact 2x2 squared minors in {0, 1/12}: 45 zeros, 180 equal to 1/12
    Z2 = sp.zeros(15, 15)
    zero_count = 0
    nonzero_count = 0
    for i, (r0, r1) in enumerate(PAIRS6):
        for j, (c0, c1) in enumerate(PAIRS6):
            d = S6[r0, c0] * S6[r1, c1] - S6[r0, c1] * S6[r1, c0]
            msq = exact_mod_sq(d)
            if msq == 0:
                Z2[i, j] = sp.Integer(1)
                zero_count += 1
            else:
                assert msq == sp.Rational(1, 12), f"Unexpected 2x2 minor^2: {msq}"
                nonzero_count += 1
    assert zero_count == 45 and nonzero_count == 180
    assert Z2 == Z2.T, "Z2 must be symmetric"
    assert Z2.trace() == 5, "Tr(Z2) must be 5"

    # Verify each row Phi(I) is a distinct 1-factor (syntheme) of K_6!
    synthemes = set()
    for i, I_pair in enumerate(PAIRS6):
        js = [PAIRS6[j] for j in range(15) if Z2[i, j] == 1]
        assert len(js) == 3, f"Row {I_pair} does not have degree 3"
        union_verts = set()
        for p in js:
            union_verts.update(p)
        assert union_verts == {0, 1, 2, 3, 4, 5}, f"Row {I_pair} is not a 1-factor"
        synthemes.add(frozenset(js))
    assert len(synthemes) == 15, "Phi must be a bijection onto all 15 synthemes"

    # Verify exact spectrum of Z2: {3^1, 2^5, 0^5, (-2)^4}
    char_ev = Z2.eigenvals()
    assert char_ev == {
        sp.Integer(3): 1,
        sp.Integer(2): 5,
        sp.Integer(0): 5,
        sp.Integer(-2): 4,
    }, f"Unexpected Spec(Z2): {char_ev}"

    # 4. Exact 3x3 squared minors in {1/24, 1/8}: 40 high, 360 low
    H3_pairs: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]] = []
    high_count = 0
    low_count = 0
    for I3 in TRIPLES6:
        for J3 in TRIPLES6:
            sub = S6.extract(list(I3), list(J3))
            d = sub.det(method="berkowitz")
            msq = exact_mod_sq(d)
            if msq == sp.Rational(1, 8):
                high_count += 1
                if 0 in I3 and 0 in J3:
                    H3_pairs.append((I3, J3))
            else:
                assert msq == sp.Rational(1, 24), f"Unexpected 3x3 minor^2: {msq}"
                low_count += 1
    assert high_count == 40 and low_count == 360
    assert len(H3_pairs) == 10

    # Verify H3_pairs defines a fixed-point-free involution tau on the 10 bisections
    tau_map = {I3: J3 for I3, J3 in H3_pairs}
    assert len(tau_map) == 10
    for I3, J3 in tau_map.items():
        assert I3 != J3, "tau must be fixed-point-free"
        assert tau_map[J3] == I3, "tau must be an involution"
        # Verify all 4 complementary combinations (I, J), (I, J^c), (I^c, J), (I^c, J^c) are high
        for II in (I3, comp3(I3)):
            for JJ in (J3, comp3(J3)):
                d = S6.extract(list(II), list(JJ)).det(method="berkowitz")
                assert exact_mod_sq(d) == sp.Rational(1, 8)

    # Confirm F_Phi(S_6) = 0 and G_H3(S_6) = 40 * (1/8) = 5
    assert sp.Integer(40) * sp.Rational(1, 8) == sp.Integer(5)
    return Z2, H3_pairs


def verify_conservation_identity_U6(
    Z2: sp.Matrix,
    H3_pairs: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]],
) -> None:
    """Verify the exact 15x15 integer identity underlying Theorem 1:
        4*(C2_sym + Z2) - sum_{a,b} C1_sym[a,b] K_{a,b} = -16 * J_15
    which yields 4*(F_Phi(U) + G_H3(U)) = 80 + 180 - 16*15 = 20 => F_Phi + G_H3 = 5
    for EVERY U in U(6)."""
    C1_sym = sp.zeros(6, 6)
    C2_sym = sp.zeros(15, 15)
    for I3, J3 in H3_pairs:
        for II, JJ in ((I3, J3), (comp3(I3), comp3(J3))):
            for a in II:
                for b in JJ:
                    C1_sym[a, b] += 1
            for I2 in itertools.combinations(II, 2):
                for J2 in itertools.combinations(JJ, 2):
                    C2_sym[PAIR6_IDX[I2], PAIR6_IDX[J2]] += 1

    # Total weight sum_{a,b} C1_sym[a,b] = 20 * 9 = 180
    assert sum(C1_sym) == sp.Integer(180)

    # Build sum_{a,b} C1_sym[a,b] K_{a,b}
    K_weighted = sp.zeros(15, 15)
    for i, I2 in enumerate(PAIRS6):
        for j, J2 in enumerate(PAIRS6):
            acc = sp.Integer(0)
            for a in I2:
                for b in J2:
                    acc += C1_sym[a, b]
            K_weighted[i, j] = acc

    lhs = 4 * (C2_sym + Z2) - K_weighted
    rhs = -16 * sp.ones(15, 15)
    assert lhs == rhs, "Combinatorial conservation identity failed!"

    # Also cross-check F_Phi(U) + G_H3(U) = 5 directly on a non-trivial exact rational
    # orthogonal matrix and a non-trivial exact cyclotomic unitary matrix!
    # Exact 6x6 rational orthogonal: O_a (+) O_b using 3x3 Householder blocks
    # H(u) = I - 2 u u^T / (u.u), with u = (1, 2, 2, 0, 1, 1) -> u.u = 11
    u = sp.Matrix([1, 2, 2, 0, 1, 1])
    O_rat = sp.eye(6) - sp.Rational(2, 11) * (u * u.T)
    assert O_rat.T * O_rat == sp.eye(6)
    # Also multiply by a non-trivial permutation + another Householder v = (2, -1, 0, 1, 2, -1) (v.v = 11)
    v = sp.Matrix([2, -1, 0, 1, 2, -1])
    O_rat2 = (sp.eye(6) - sp.Rational(2, 11) * (v * v.T)) * O_rat
    assert O_rat2.T * O_rat2 == sp.eye(6)

    # Complex exact unitary: Householder with w_vec = (1, I, 1+I, 0, 1-I, 2) -> ||w||^2 = 1+1+2+0+2+4 = 10
    w_vec = sp.Matrix([1, I, 1 + I, 0, 1 - I, 2])
    U_ex = (sp.eye(6) - sp.Rational(2, 10) * (w_vec * w_vec.H)) * O_rat2
    assert sp.expand(U_ex.H * U_ex) == sp.eye(6)

    for M in (O_rat2, U_ex):
        f_val = sp.Integer(0)
        for i, (r0, r1) in enumerate(PAIRS6):
            for j, (c0, c1) in enumerate(PAIRS6):
                if Z2[i, j] == 1:
                    d = M[r0, c0] * M[r1, c1] - M[r0, c1] * M[r1, c0]
                    f_val += exact_mod_sq(d)
        g_val = sp.Integer(0)
        for I3, J3 in H3_pairs:
            for II in (I3, comp3(I3)):
                for JJ in (J3, comp3(J3)):
                    d = M.extract(list(II), list(JJ)).det(method="berkowitz")
                    g_val += exact_mod_sq(d)
        assert sp.simplify(f_val + g_val - 5) == 0, f"F+G != 5: {f_val} + {g_val}"
        if M == O_rat2:
            assert sp.Integer(1) <= f_val <= sp.Integer(5)
            assert sp.Integer(0) <= g_val <= sp.Integer(4)


def verify_720_permutations(
    Z2: sp.Matrix,
    H3_pairs: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]],
) -> None:
    """Verify exact {1, 5} dichotomy across all 720 permutations in S_6 (360 vs 360)."""
    H3_set = set()
    for I3, J3 in H3_pairs:
        for II in (I3, comp3(I3)):
            for JJ in (J3, comp3(J3)):
                H3_set.add((II, JJ))
    assert len(H3_set) == 40

    count_1 = 0
    count_5 = 0
    for perm in itertools.permutations(range(6)):
        f_val = 0
        for i, (a, b) in enumerate(PAIRS6):
            j_pair = (perm[a], perm[b]) if perm[a] < perm[b] else (perm[b], perm[a])
            if Z2[i, PAIR6_IDX[j_pair]] == 1:
                f_val += 1
        g_val = 0
        for I3 in TRIPLES6:
            img = tuple(sorted((perm[I3[0]], perm[I3[1]], perm[I3[2]])))
            if (I3, img) in H3_set:
                g_val += 1
        assert f_val + g_val == 5
        if f_val == 1:
            assert g_val == 4
            count_1 += 1
        elif f_val == 5:
            assert g_val == 0
            count_5 += 1
        else:
            raise AssertionError(f"Unexpected F(P_sigma) = {f_val}")
    assert count_1 == 360 and count_5 == 360


def verify_spin6_and_cl10(
    H3_pairs: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]]
) -> None:
    """Verify exact SU(4) -> SO(6) double cover, Lambda^3_+ <-> Sym^2(C^4)
    identification with the 10 symmetric 2-qubit Paulis, exact four-qubit Pauli
    decomposition into two commuting 5-cliques, and exact 32x32 Cl_10 Dirac
    anticommutation {Gamma_mu, Gamma_nu} = 2 delta_{mu,nu} I_32."""
    # 1. Explicit Hodge-self-dual skew-symmetric 4x4 basis A_0..A_5 (scaled by sqrt(2))
    def skew4(entries: Dict[Tuple[int, int], sp.Expr]) -> sp.Matrix:
        M = sp.zeros(4, 4)
        for (a, b), val in entries.items():
            M[a, b] = val
            M[b, a] = -val
        return M

    s2 = sp.sqrt(2)
    A_basis = [
        skew4({(0, 1): 1, (2, 3): 1}) / s2,
        skew4({(0, 1): I, (2, 3): -I}) / s2,
        skew4({(0, 2): 1, (1, 3): -1}) / s2,
        skew4({(0, 2): I, (1, 3): I}) / s2,
        skew4({(0, 3): 1, (1, 2): 1}) / s2,
        skew4({(0, 3): I, (1, 2): -I}) / s2,
    ]
    for a in range(6):
        assert A_basis[a].T == -A_basis[a]
        for b in range(6):
            ip = sp.expand((A_basis[a].H * A_basis[b]).trace() / 2)
            assert ip == (1 if a == b else 0)
            # Clifford relation A_a conj(A_b) + A_b conj(A_a) = -delta_{ab} I_4
            ac = sp.expand(
                A_basis[a] * A_basis[b].conjugate()
                + A_basis[b] * A_basis[a].conjugate()
            )
            assert ac == (-sp.eye(4) if a == b else sp.zeros(4, 4))

    # 2. Construct the 10 normalized symmetric 4x4 matrices S_k = sqrt(2) * A_a * conj(A_b) * A_c
    #    and verify Hodge duality sqrt(2) * A_d * conj(A_e) * A_f = +/- i * S_k on complements!
    S_mats: List[sp.Matrix] = []
    for a, b, c in BISECTIONS0:
        M = sp.expand(sp.sqrt(2) * A_basis[a] * A_basis[b].conjugate() * A_basis[c])
        assert M == M.T, f"S_({a},{b},{c}) not symmetric"
        d, e, f = comp3((a, b, c))
        Mc = sp.expand(sp.sqrt(2) * A_basis[d] * A_basis[e].conjugate() * A_basis[f])
        assert sp.expand(Mc - I * M) == sp.zeros(4, 4) or sp.expand(Mc + I * M) == sp.zeros(4, 4), (
            f"Complement Hodge identity failed for {(a,b,c)}"
        )
        S_mats.append(M)
    for k in range(10):
        for l in range(10):
            ip = sp.expand((S_mats[k].H * S_mats[l]).trace())
            assert ip == (1 if k == l else 0)

    # 3. Verify each 2*S_k is up to phase {+/-1, +/-i} one of the 10 symmetric 2-qubit Paulis
    I2 = sp.eye(2)
    X = sp.Matrix([[0, 1], [1, 0]])
    Y = sp.Matrix([[0, -I], [I, 0]])
    Z = sp.Matrix([[1, 0], [0, -1]])

    def kron(*mats: sp.Matrix) -> sp.Matrix:
        res = mats[0]
        for m in mats[1:]:
            res = sp.kronecker_product(res, m)
        return res

    tau_idx = {BISECTIONS0.index(I3): BISECTIONS0.index(J3) for I3, J3 in H3_pairs}
    # Verify exact match of the 5 unordered pairs {S_k, S_{tau(k)}} with the 5 Pauli pairs!
    expected_pairs = [
        (kron(I2, I2), kron(X, I2)),
        (kron(Z, I2), kron(X, Z)),
        (kron(Z, Z), kron(X, X)),
        (kron(I2, Z), kron(Y, Y)),
        (kron(I2, X), kron(Z, X)),
    ]

    def up_to_unit_phase(M1: sp.Matrix, M2: sp.Matrix) -> bool:
        for ph in (sp.Integer(1), sp.Integer(-1), I, -I):
            if sp.expand(M1 - ph * M2) == sp.zeros(*M1.shape):
                return True
        return False

    matched_pairs = 0
    for P, Q in expected_pairs:
        found = False
        for k, tk in tau_idx.items():
            if up_to_unit_phase(2 * S_mats[k], P) and up_to_unit_phase(2 * S_mats[tk], Q):
                found = True
                break
        assert found, "Expected Pauli pair not matched!"
        matched_pairs += 1
    assert matched_pairs == 5

    # 4. Exact verification of the spin map O_V and |(Sym^2 V)_{k,l}|^2 = det^2 + det_c^2
    # on an exact non-trivial SU(4) matrix!
    # Use V = (1/2) * [[1, 1, 1, 1], [1, i, -1, -i], [1, -1, 1, -1], [1, -i, -1, i]] (DFT_4)
    # Wait: det(DFT_4) = i (or -i), multiply by a phase? Even simpler:
    # Exact SU(4) matrix via Cayley transform of skew-Hermitian matrix K over Q(i), or
    # product of exact rational/Gaussian SU(2) blocks!
    # V1 = (1/5) [[3+4i, 0], [0, 3-4i]] -> det = 1!
    # Better: V_a = (1/5) [[3, 4i], [4i, 3]] (det = (9+16)/25 = 1!), mixed across qubits!
    B1 = sp.Matrix([[3, 4 * I], [4 * I, 3]]) / 5
    B2 = sp.Matrix([[4, 3], [-3, 4]]) / 5
    V_left = sp.diag(B1, B2)
    P_mid = sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
    # Note det(P_mid) = -1, so conjugate by P_mid (det = +1)
    V_ex = sp.expand(V_left * P_mid * sp.diag(B2, B1) * P_mid)
    assert sp.expand(V_ex.H * V_ex) == sp.eye(4)
    assert sp.expand(V_ex.det()) == 1

    O_V = sp.zeros(6, 6)
    for a in range(6):
        for b in range(6):
            c = sp.expand((A_basis[a].H * (V_ex * A_basis[b] * V_ex.T)).trace() / 2)
            assert sp.im(c) == 0, f"O_V[{a},{b}] not real: {c}"
            O_V[a, b] = sp.re(c)
    assert sp.expand(O_V.T * O_V) == sp.eye(6)
    assert sp.expand(O_V.det(method="berkowitz")) == 1

    # Verify exact match of ALL 100 entries |(Sym^2 V)_{k,l}|^2 == det(O_V[I_k, I_l])^2 + det(O_V[I_k, I_l^c])^2
    for k, Ik in enumerate(BISECTIONS0):
        for l, Jl in enumerate(BISECTIONS0):
            lhs = exact_mod_sq(sp.expand((S_mats[k].H * V_ex * S_mats[l] * V_ex.T).trace()))
            d1 = O_V.extract(list(Ik), list(Jl)).det(method="berkowitz")
            d2 = O_V.extract(list(Ik), list(comp3(Jl))).det(method="berkowitz")
            rhs = sp.expand(d1 * d1 + d2 * d2)
            assert lhs == rhs, f"Sym^2 mismatch at ({k},{l}): {lhs} != {rhs}"

    # 5. Build the 10 four-qubit Paulis W_0..W_9 and verify the exact Cl_10 32x32 Dirac algebra!
    W_10: List[sp.Matrix] = []
    for P, Q in expected_pairs:
        W_10.append(kron(P, Q.conjugate()))
        W_10.append(kron(Q, P.conjugate()))
    assert len(W_10) == 10

    # Verify exact match H(V_ex) == sum_k |<v, W_k u>|^2
    u = sp.Matrix(16, 1, lambda idx, _: sp.conjugate(V_ex[idx // 4, idx % 4])) / 2
    v = sp.Matrix(16, 1, lambda idx, _: V_ex[idx // 4, idx % 4]) / 2
    assert sp.expand((u.H * u)[0]) == 1 and sp.expand((v.H * v)[0]) == 1

    H_tr = sp.Integer(0)
    for k, tk in tau_idx.items():
        H_tr += exact_mod_sq(sp.expand((S_mats[k].H * V_ex * S_mats[tk] * V_ex.T).trace()))
    H_W = sp.Integer(0)
    for W in W_10:
        H_W += exact_mod_sq(sp.expand((v.H * W * u)[0]))
    assert H_tr == H_W, f"H_tr != H_W: {H_tr} != {H_W}"
    assert sp.Integer(0) <= H_W <= sp.Integer(2)

    # Exact partition into two commuting 5-cliques of mutually anticommuting Hermitian unitaries
    A_idx = [0, 3, 5, 6, 8]
    B_idx = [1, 2, 4, 7, 9]
    A_clique = [W_10[i] for i in A_idx]
    B_clique = [W_10[i] for i in B_idx]
    I16 = sp.eye(16)
    Z16 = sp.zeros(16, 16)

    for clq in (A_clique, B_clique):
        for i in range(5):
            assert clq[i].H == clq[i]
            for j in range(5):
                ac = clq[i] * clq[j] + clq[j] * clq[i]
                assert ac == (2 * I16 if i == j else Z16)
    for i in range(5):
        for j in range(5):
            assert A_clique[i] * B_clique[j] == B_clique[j] * A_clique[i]

    # Assemble the 10 chiral 32x32 Cl_10 Dirac matrices and verify {Gamma_mu, Gamma_nu} = 2 delta I_32
    Gammas: List[sp.Matrix] = []
    for A in A_clique:
        Gammas.append(sp.BlockMatrix([[Z16, A], [A, Z16]]).as_explicit())
    for B in B_clique:
        Gammas.append(sp.BlockMatrix([[Z16, I * B], [-I * B, Z16]]).as_explicit())

    I32 = sp.eye(32)
    Z32 = sp.zeros(32, 32)
    for mu in range(10):
        assert Gammas[mu].H == Gammas[mu]
        for nu in range(10):
            ac = Gammas[mu] * Gammas[nu] + Gammas[nu] * Gammas[mu]
            assert ac == (2 * I32 if mu == nu else Z32)


def verify_n4_rational_witness() -> None:
    """Verify exact rational SO(4) witness O_4 and 5-term integer facet L_4 certifying O_4 not in M_4."""
    O4 = sp.Matrix(
        [
            [4, -2, -2, -1],
            [2, 4, -1, 2],
            [2, 1, 4, -2],
            [1, -2, 2, 4],
        ]
    ) / 5
    assert O4.T * O4 == sp.eye(4)
    assert O4.det() == 1

    # 5-term integer functional on 2x2 squared minors:
    # L_4(U) = -|det U[{0,1},{2,3}]|^2 + |det U[{0,2},{0,2}]|^2
    #          + |det U[{0,3},{0,2}]|^2 + |det U[{0,3},{1,2}]|^2 + |det U[{0,3},{1,3}]|^2
    terms = [
        ((0, 1), (2, 3), -1),
        ((0, 2), (0, 2), +1),
        ((0, 3), (0, 2), +1),
        ((0, 3), (1, 2), +1),
        ((0, 3), (1, 3), +1),
    ]

    def eval_L4(M: sp.Matrix) -> sp.Expr:
        acc = sp.Integer(0)
        for (r0, r1), (c0, c1), coeff in terms:
            d = M[r0, c0] * M[r1, c1] - M[r0, c1] * M[r1, c0]
            acc += coeff * exact_mod_sq(d)
        return acc

    # Check all 24 permutations in S_4 satisfy L_4(P_sigma) <= 1
    max_S4 = sp.Integer(-100)
    for perm in itertools.permutations(range(4)):
        P = sp.zeros(4, 4)
        for r, c in enumerate(perm):
            P[r, c] = 1
        v = eval_L4(P)
        assert v <= 1, f"Permutation {perm} exceeded 1: {v}"
        if v > max_S4:
            max_S4 = v
    assert max_S4 == 1

    val_O4 = eval_L4(O4)
    assert val_O4 == sp.Rational(639, 625), f"Expected 639/625, got {val_O4}"
    assert val_O4 > max_S4


def audit_zero_float_ast(file_path: Path) -> None:
    """AST audit confirming zero floating-point literals or float()/np calls."""
    tree = ast.parse(file_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal detected at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in {"float", "numpy", "np", "scipy"}:
            raise AssertionError(f"Forbidden float/numeric symbol {node.id} at line {node.lineno}")


def main() -> None:
    audit_zero_float_ast(Path(__file__))
    Z2, H3_pairs = verify_tao_S6_and_sylvester()
    verify_conservation_identity_U6(Z2, H3_pairs)
    verify_720_permutations(Z2, H3_pairs)
    verify_spin6_and_cl10(H3_pairs)
    verify_n4_rational_witness()
    print("ZERO_FLOAT_AST_CLEAN")
    print("ALL_EXACT_SYMBOLIC_THEOREMS_VERIFIED")


if __name__ == "__main__":
    main()

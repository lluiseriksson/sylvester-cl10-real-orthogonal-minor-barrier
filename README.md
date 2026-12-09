# Sylvester's Outer Automorphism, $\mathrm{Cl}_{10}$ Spinor Bounds, and the Failure of Real-Orthogonal Minor Convexity for $U(n)$ ($n \ge 6$)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
**Manuscript License:** CC-BY-4.0 · **Code & Lean 4 License:** MIT

## Overview

For $U \in U(n)$, let $m(U) = \bigl(|\det U[I, J]|^2\bigr)_{1 \le |I| = |J| \le n}$ denote its vector of squared minor moduli, and let
$$\mathcal{M}_n := \operatorname{conv}\{m(P_\sigma) : \sigma \in S_n\}, \qquad \mathcal{O}_n := \{m(O) : O \in O(n)\}, \qquad \mathcal{U}_n := \{m(U) : U \in U(n)\}.$$

In a breakthrough resolution of the $n=4$ **Marcus–de Oliveira Conjecture** (Marcus 1973; de Oliveira 1982), Dongzhe Zheng (2026) proved that $\mathcal{U}_4 \subseteq \operatorname{conv}(\mathcal{O}_4)$ (indeed, every $m(U)$ for $U \in U(4)$ is a convex combination of two real orthogonal minor vectors), reducing the complex $4 \times 4$ conjecture to the real orthogonal group.

This work proves an **unconditional barrier** against lifting real-orthogonal minor convexity to dimensions $n \ge 6$, via an unexpected bridge connecting **Sylvester's (1844) exceptional outer automorphism of $S_6$**, **Tao's (2004) $6 \times 6$ complex Hadamard matrix $S_6$**, the double cover **$\mathrm{Spin}(6) \cong SU(4) \to SO(6)$**, and the **chiral Dirac algebra $\mathrm{Cl}_{10}$**:

1. **Exact $U(6)$ Minor Conservation Law (Theorem 1):** Let $\Phi : \binom{[6]}{2} \to \mathcal{S}_{15}$ be Sylvester's polarity bijection defined by the $45$ vanishing $2\times 2$ minors of Tao's $S_6$, and let $H_3 \subset \binom{[6]}{3}^2$ be the $40$ maximal $3\times 3$ minors of $S_6$ ($10$ complementary bisection pairs linked by a fixed-point-free involution $\tau$). For **every** unitary matrix $U \in U(6)$,
   $$F_\Phi(U) + G_{H_3}(U) = 5,$$
   where $F_\Phi(U) := \sum_I \sum_{J \in \Phi(I)} |\det U[I, J]|^2$ and $G_{H_3}(U) := \sum_{(I,J)\in H_3} |\det U[I, J]|^2$. In particular, $0 \le F_\Phi(U) \le 5$ on $U(6)$, with Tao's $S_6$ attaining the extremal point $F_\Phi(S_6) = 0, \, G_{H_3}(S_6) = 5$.
2. **Exact $\mathrm{Spin}(6) \to \mathrm{Cl}_{10}$ Spectral Barrier on $O(6)$ (Theorem 2):** For **every** real orthogonal matrix $O \in O(6)$,
   $$1 \;\le\; F_\Phi(O) \;\le\; 5 \qquad \Longleftrightarrow \qquad 0 \;\le\; G_{H_3}(O) \;\le\; 4,$$
   with both endpoints sharply attained (across all $720$ permutations $P_\sigma \in S_6$, $F_\Phi(P_\sigma) \in \{1, 5\}$ splits evenly $360/360$). The proof lifts $SO(6)$ to $SU(4)$, identifies $\Lambda^3_+(\mathbb{C}^6) \cong \operatorname{Sym}^2(\mathbb{C}^4)$ with the $10$ symmetric two-qubit Pauli matrices, decomposes the resulting $10$ four-qubit Pauli operators into two commuting $5$-cliques of mutually anticommuting Hermitian unitaries, and closes in four lines via a general chiral $\mathrm{Cl}_{2m}$ operator bound.
3. **All-$n \ge 6$ Separation Barrier (Theorem 3):** For every $n \ge 6$ and $\eta \in (0, 1)$, setting $M \ge \frac{5(1-\eta)}{\eta}$ (e.g., $M=5$ at $\eta = \frac{1}{2}$), the linear minor functional
   $$\mathcal{F}_{n, M}(U) := F_\Phi\bigl(U[\{0,\dots,5\}, \{0,\dots,5\}]\bigr) + M \sum_{r=6}^{n-1}\bigl(1 - |U_{rr}|^2\bigr)$$
   satisfies $\mathcal{F}_{n, M}(O) \ge 1 - \eta$ for **all** $O \in O(n)$ (e.g., $\mathcal{F}_{n, 5}(O) \ge \frac{1}{2}$), whereas $\mathcal{F}_{n, M}(S_6 \oplus I_{n-6}) = 0$. Hence **$\mathcal{U}_n \not\subseteq \operatorname{conv}(\mathcal{O}_n)$ for every $n \ge 6$**.
4. **Dimensional Hierarchy & Open $n=5$ Boundary (Theorem 4):** We exhibit an explicit rational witness $O_4 \in SO(4) \cap \mathbb{Q}^{4\times 4}$ and $5$-term integer facet certifying $\mathcal{O}_4 \not\subset \mathcal{M}_4$ ($L_4(O_4) = \frac{639}{625} > 1 \ge \max_{\sigma\in S_4} L_4(P_\sigma)$), establish the strict chain $\mathcal{M}_n \subsetneq \operatorname{conv}(\mathcal{O}_n) \subsetneq \operatorname{conv}(\mathcal{U}_n)$ for all $n \ge 6$, verify that Tao's $S_6$ remains consistent with the Marcus–de Oliveira determinantal conjecture itself across random spectra, and report systematic zero-gap evidence in $n=5$ motivating the open question of whether $n=6$ is the exact minimal threshold.

## Verification Artifacts

| Layer | File | Scope & Guarantees |
| :--- | :--- | :--- |
| **Lean 4.36.0 (standalone, zero-Mathlib)** | `lean/SylvesterCliffordBarrier.lean`, `lean/AuditAxioms.lean` | 23 machine-checked theorems (`-DwarningAsError=true`, `0 sorry`, `0 native_decide`, core axioms only): $\mathbb{Z}[\omega]$ unitarity & minor spectra of Tao's $S_6$, Sylvester structure of $Z_2$ and $H_3$, exact $15\times 15$ integer conservation identity, all $720$ permutations of $S_6$, two commuting $\mathrm{Cl}_5$ cliques and $\mathrm{Cl}_{10}$ anticommutation over $\mathbb{Z}[i]$, universal Clifford closure & all-$n$ Young/singular-value lifting inequalities, and exact $n=4$ witness $O_4$. |
| **Zero-Float SymPy Verification** | `scripts/verify_zero_float.py`, `tests/test_verification.py` | 6/6 `pytest` assertions + AST audit (`ZERO_FLOAT_AST_CLEAN`): exact symbolic verification of $S_6$, $Z_2$ spectrum $\{3^1, 2^5, 0^5, (-2)^4\}$, $U(6)$ conservation identity, $SU(4) \to SO(6)$ spin map & $\operatorname{Sym}^2(\mathbb{C}^4)$ 100-entry match, full $32\times 32$ $\mathrm{Cl}_{10}$ Dirac algebra, and $O_4 \notin \mathcal{M}_4$. |
| **Numerical Figure Data** | `scripts/generate_figure_data.py`, `data/fig_data.json` | 20,000 Haar-random $O(6)$ and $U(6)$ evaluations, exact Schur unitary geodesic $I_6 \to S_6$, and $O(7)$ lifting curve. |
| **Manuscript** | `paper/main.tex`, `paper/references.bib` | Complete self-contained proofs and PGFPlots/TikZ figures. |

## Reproducing All Checks

```bash
# 1. Zero-float symbolic verification & AST audit
python scripts/verify_zero_float.py
pytest -v

# 2. Lean 4.36.0 standalone verification (-DwarningAsError=true) & axiom audit
lake build SylvesterCliffordBarrier
lake env lean lean/AuditAxioms.lean

# 3. Regenerate numerical figure dataset (requires numpy, scipy)
python scripts/generate_figure_data.py
```

## AI Assistance Disclosure

Computational exploration, algebraic simplification, Lean 4 proof mechanization, and manuscript drafting were carried out with the assistance of Google Antigravity. All theorems, proofs, Lean 4 certificates, and symbolic scripts have been independently audited and verified end-to-end by the author.

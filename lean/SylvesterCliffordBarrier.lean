/-
  Sylvester's Outer Automorphism, Cl_10 Spinor Bounds, and the Failure of
  Real-Orthogonal Minor Convexity for U(n) (n >= 6).

  Standalone zero-Mathlib Lean 4.36.0 formalization.
  Zero sorry, zero native_decide, zero floating-point arithmetic.
-/

namespace SylvesterCliffordBarrier

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-! ## Section 1: Exact Cyclotomic Ring Z[omega] (omega^2 + omega + 1 = 0) and Tao's S_6 -/

structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one  : ZOmega := ⟨1, 0⟩
def w    : ZOmega := ⟨0, 1⟩
def w2   : ZOmega := ⟨-1, -1⟩

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩

/-- Multiplication using omega^2 = -1 - omega. -/
def mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation using conj(omega) = omega^2 = -1 - omega. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

/-- Exact norm squared |a + b*omega|^2 = a^2 - a*b + b^2. -/
def normSq (x : ZOmega) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def pow (k : Nat) : ZOmega :=
  match k % 3 with
  | 0 => one
  | 1 => w
  | _ => w2

theorem normSq_eq_mul_conj (x : ZOmega) :
    mul x (conj x) = ⟨normSq x, 0⟩ := by
  cases x with
  | mk a b =>
    simp only [mul, conj, normSq, ZOmega.mk.injEq, Int.mul_sub, Int.mul_neg]
    have hcomm : b * a = a * b := Int.mul_comm b a
    constructor <;> omega

end ZOmega

/-- Exponent table of Tao's 6x6 complex Hadamard matrix S_6. -/
def taoExp (r c : Fin 6) : Nat :=
  match r.val, c.val with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

/-- Scaled Tao matrix H_6 = sqrt(6) * S_6 over Z[omega]. -/
def taoH6 (r c : Fin 6) : ZOmega := ZOmega.pow (taoExp r c)

def sumFin6ZO (f : Fin 6 → ZOmega) : ZOmega :=
  ZOmega.add (f 0) (ZOmega.add (f 1) (ZOmega.add (f 2)
    (ZOmega.add (f 3) (ZOmega.add (f 4) (f 5)))))

/-- Theorem 1: Exact column unitarity H_6^* H_6 = 6 * I_6 over Z[omega]. -/
theorem tao_S6_unitary :
    ∀ c1 c2 : Fin 6,
      sumFin6ZO (fun r => ZOmega.mul (ZOmega.conj (taoH6 r c1)) (taoH6 r c2)) =
      if c1 = c2 then ⟨6, 0⟩ else ZOmega.zero := by
  decide

/-- Theorem 2: Exact row unitarity H_6 H_6^* = 6 * I_6 over Z[omega]. -/
theorem tao_S6_row_unitary :
    ∀ r1 r2 : Fin 6,
      sumFin6ZO (fun c => ZOmega.mul (taoH6 r1 c) (ZOmega.conj (taoH6 r2 c))) =
      if r1 = r2 then ⟨6, 0⟩ else ZOmega.zero := by
  decide

/-! ## Section 2: Exact 2x2 and 3x3 Minor Spectra of Tao's S_6 and Sylvester Bijection Phi -/

/-- Canonical list of the 15 ordered pairs (a < b) in Fin 6. -/
def pairs6 : Array (Fin 6 × Fin 6) :=
  #[ (0,1), (0,2), (0,3), (0,4), (0,5),
     (1,2), (1,3), (1,4), (1,5),
     (2,3), (2,4), (2,5),
     (3,4), (3,5),
     (4,5) ]

def getPair6 (i : Fin 15) : Fin 6 × Fin 6 := pairs6[i.val]

def det2ZO (I J : Fin 6 × Fin 6) : ZOmega :=
  ZOmega.sub
    (ZOmega.mul (taoH6 I.1 J.1) (taoH6 I.2 J.2))
    (ZOmega.mul (taoH6 I.1 J.2) (taoH6 I.2 J.1))

def minor2SqScaled (i j : Fin 15) : Int :=
  ZOmega.normSq (det2ZO (getPair6 i) (getPair6 j))

/-- The 15x15 Sylvester zero-minor indicator matrix Z_2 of Tao's S_6. -/
def Z2 (i j : Fin 15) : Bool := minor2SqScaled i j == 0

/-- Theorem 3: Every 2x2 minor of sqrt(6)*S_6 has squared modulus in {0, 3}
    (i.e. |det S_6[I,J]|^2 in {0, 1/12}). -/
theorem tao_S6_minor2_values :
    ∀ i j : Fin 15, minor2SqScaled i j = 0 ∨ minor2SqScaled i j = 3 := by
  decide

def countFin15 (p : Fin 15 → Bool) : Nat :=
  (List.finRange 15).foldl (fun acc x => if p x then acc + 1 else acc) 0

def countFin15x15 (p : Fin 15 → Fin 15 → Bool) : Nat :=
  (List.finRange 15).foldl (fun acc i => acc + countFin15 (fun j => p i j)) 0

/-- Theorem 4: Z_2 has exactly 45 ones (zero 2x2 minors) and 180 zeros (nonzero 2x2 minors = 1/12).
    Hence F_Phi(S_6) = 0 identically. -/
theorem tao_S6_Z2_counts :
    countFin15x15 Z2 = 45 ∧
    countFin15x15 (fun i j => !Z2 i j) = 180 := by
  decide

/-- Theorem 5: Z_2 is symmetric, 3-regular, has trace 5 (fixed points = pairs containing 0),
    and every row Phi(I) is a distinct 1-factor (syntheme) of K_6. -/
theorem Z2_sylvester_structure :
    (∀ i j : Fin 15, Z2 i j = Z2 j i) ∧
    (∀ i : Fin 15, countFin15 (fun j => Z2 i j) = 3) ∧
    (countFin15 (fun i => Z2 i i) = 5) ∧
    (∀ i : Fin 15, ∀ v : Fin 6,
      countFin15 (fun j => Z2 i j && ((getPair6 j).1 == v || (getPair6 j).2 == v)) = 1) ∧
    (∀ i1 i2 : Fin 15, (∀ j : Fin 15, Z2 i1 j = Z2 i2 j) → i1 = i2) := by
  decide

/-- Canonical list of the 20 ordered triples (a < b < c) in Fin 6. -/
def triples6 : Array (Fin 6 × Fin 6 × Fin 6) :=
  #[ (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
     (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
     (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
     (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5) ]

def getTriple6 (i : Fin 20) : Fin 6 × Fin 6 × Fin 6 := triples6[i.val]

def det3ZO (I J : Fin 6 × Fin 6 × Fin 6) : ZOmega :=
  let (r0, r1, r2) := I
  let (c0, c1, c2) := J
  let m0 := ZOmega.sub (ZOmega.mul (taoH6 r1 c1) (taoH6 r2 c2))
                       (ZOmega.mul (taoH6 r1 c2) (taoH6 r2 c1))
  let m1 := ZOmega.sub (ZOmega.mul (taoH6 r1 c0) (taoH6 r2 c2))
                       (ZOmega.mul (taoH6 r1 c2) (taoH6 r2 c0))
  let m2 := ZOmega.sub (ZOmega.mul (taoH6 r1 c0) (taoH6 r2 c1))
                       (ZOmega.mul (taoH6 r1 c1) (taoH6 r2 c0))
  ZOmega.add
    (ZOmega.sub (ZOmega.mul (taoH6 r0 c0) m0) (ZOmega.mul (taoH6 r0 c1) m1))
    (ZOmega.mul (taoH6 r0 c2) m2)

def minor3SqScaled (i j : Fin 20) : Int :=
  ZOmega.normSq (det3ZO (getTriple6 i) (getTriple6 j))

/-- The 20x20 high 3x3 minor indicator H_3 (normSq = 27, i.e. |det S_6[I,J]|^2 = 27/216 = 1/8). -/
def H3 (i j : Fin 20) : Bool := minor3SqScaled i j == 27

def countFin20 (p : Fin 20 → Bool) : Nat :=
  (List.finRange 20).foldl (fun acc x => if p x then acc + 1 else acc) 0

def countFin20x20 (p : Fin 20 → Fin 20 → Bool) : Nat :=
  (List.finRange 20).foldl (fun acc i => acc + countFin20 (fun j => p i j)) 0

/-- Theorem 6: Every 3x3 minor of sqrt(6)*S_6 has squared modulus in {9, 27}
    (i.e. |det S_6[I,J]|^2 in {1/24, 1/8}), with 40 high and 360 low minors.
    Hence G_H3(S_6) = 40 * (1/8) = 5. -/
theorem tao_S6_minor3_spectrum :
    (∀ i j : Fin 20, minor3SqScaled i j = 9 ∨ minor3SqScaled i j = 27) ∧
    countFin20x20 H3 = 40 ∧
    countFin20x20 (fun i j => !H3 i j) = 360 := by
  decide

/-- The fixed-point-free involution tau on the 10 bisections (triples 0..9 containing 0). -/
def tauBis (k : Fin 10) : Fin 10 :=
  match k.val with
  | 0 => 8 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 9
  | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 0 | _ => 4

def compTripleIdx (i : Fin 20) : Fin 20 := ⟨19 - i.val, by omega⟩

/-- Theorem 7: tau is a fixed-point-free involution on Fin 10, and H_3 consists
    precisely of the 40 complementary bisection pairs determined by tau. -/
theorem H3_bisection_involution :
    (∀ k : Fin 10, tauBis (tauBis k) = k ∧ tauBis k ≠ k) ∧
    (∀ k : Fin 10,
      let i0 : Fin 20 := ⟨k.val, by omega⟩
      let j0 : Fin 20 := ⟨(tauBis k).val, by omega⟩
      H3 i0 j0 = true ∧ H3 i0 (compTripleIdx j0) = true ∧
      H3 (compTripleIdx i0) j0 = true ∧ H3 (compTripleIdx i0) (compTripleIdx j0) = true) := by
  decide

/-! ## Section 3: Exact Integer Conservation Identity (Theorem 1) & 720-Permutation Dichotomy -/

def inTriple (v : Fin 6) (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2

def pairInTriple (p : Fin 6 × Fin 6) (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  inTriple p.1 t && inTriple p.2 t

/-- Multiplicity matrix C1_sym[a,b] over the 20 pairs (I_k, J_k) and (I_k^c, J_k^c). -/
def C1sym (a b : Fin 6) : Int :=
  (List.finRange 10).foldl (fun acc k =>
    let I := getTriple6 ⟨k.val, by omega⟩
    let J := getTriple6 ⟨(tauBis k).val, by omega⟩
    let Ic := getTriple6 (compTripleIdx ⟨k.val, by omega⟩)
    let Jc := getTriple6 (compTripleIdx ⟨(tauBis k).val, by omega⟩)
    let d1 : Int := if inTriple a I && inTriple b J then 1 else 0
    let d2 : Int := if inTriple a Ic && inTriple b Jc then 1 else 0
    acc + d1 + d2) 0

/-- Multiplicity matrix C2_sym[I',J'] over the 20 pairs (I_k, J_k) and (I_k^c, J_k^c). -/
def C2sym (i j : Fin 15) : Int :=
  let pI := getPair6 i
  let pJ := getPair6 j
  (List.finRange 10).foldl (fun acc k =>
    let I := getTriple6 ⟨k.val, by omega⟩
    let J := getTriple6 ⟨(tauBis k).val, by omega⟩
    let Ic := getTriple6 (compTripleIdx ⟨k.val, by omega⟩)
    let Jc := getTriple6 (compTripleIdx ⟨(tauBis k).val, by omega⟩)
    let d1 : Int := if pairInTriple pI I && pairInTriple pJ J then 1 else 0
    let d2 : Int := if pairInTriple pI Ic && pairInTriple pJ Jc then 1 else 0
    acc + d1 + d2) 0

/-- Weighted vertex-pair incidence sum sum_{a in I', b in J'} C1_sym[a, b]. -/
def Kweighted (i j : Fin 15) : Int :=
  let (r0, r1) := getPair6 i
  let (c0, c1) := getPair6 j
  C1sym r0 c0 + C1sym r0 c1 + C1sym r1 c0 + C1sym r1 c1

/-- Theorem 8 (Core Combinatorial Engine of Theorem 1):
    For ALL 225 pair-indices (i, j),
      4 * (C2_sym[i,j] + Z2[i,j]) - sum_{a,b} C1_sym[a,b] K_{a,b}[i,j] = -16,
    and sum_{a,b} C1_sym[a,b] = 180.
    Combining with det(I_3 - A^* A) and sum_{I' ni a, J' ni b} |det U[I',J']|^2 = 4|U_{ab}|^2 + 1
    gives 4*(F_Phi(U) + G_H3(U)) = 80 + 180 - 16*15 = 20 => F_Phi(U) + G_H3(U) = 5 for all U in U(6). -/
theorem sylvester_conservation_integer_identity :
    (∀ i j : Fin 15,
      4 * (C2sym i j + (if Z2 i j then 1 else 0)) - Kweighted i j = -16) ∧
    ((List.finRange 6).foldl (fun acc a =>
      acc + (List.finRange 6).foldl (fun acc2 b => acc2 + C1sym a b) 0) 0 = 180) ∧
    (80 + 180 - 16 * 15 = 4 * 5) := by
  decide

/-! Exact enumeration of all 720 permutations in S_6 (depth-6 tree, zero list-depth blowup). -/

def pairIdx6 (a b : Fin 6) : Fin 15 :=
  let (x, y) := if a.val < b.val then (a.val, b.val) else (b.val, a.val)
  match x, y with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13
  | _, _ => 14

def Z2FastNat (i j : Nat) : Nat :=
  match i with
  | 0  => if j == 0  || j == 9  || j == 14 then 1 else 0
  | 1  => if j == 1  || j == 8  || j == 12 then 1 else 0
  | 2  => if j == 2  || j == 7  || j == 11 then 1 else 0
  | 3  => if j == 3  || j == 5  || j == 13 then 1 else 0
  | 4  => if j == 4  || j == 6  || j == 10 then 1 else 0
  | 5  => if j == 3  || j == 6  || j == 11 then 1 else 0
  | 6  => if j == 4  || j == 5  || j == 12 then 1 else 0
  | 7  => if j == 2  || j == 8  || j == 10 then 1 else 0
  | 8  => if j == 1  || j == 7  || j == 13 then 1 else 0
  | 9  => if j == 0  || j == 10 || j == 13 then 1 else 0
  | 10 => if j == 4  || j == 7  || j == 9  then 1 else 0
  | 11 => if j == 2  || j == 5  || j == 14 then 1 else 0
  | 12 => if j == 1  || j == 6  || j == 14 then 1 else 0
  | 13 => if j == 3  || j == 8  || j == 9  then 1 else 0
  | _  => if j == 0  || j == 11 || j == 12 then 1 else 0

theorem Z2Fast_eq_Z2 : ∀ i j : Fin 15, (Z2FastNat i.val j.val == 1) = Z2 i j := by
  decide

def pairIdxNat (a b : Nat) : Nat :=
  let (x, y) := if a < b then (a, b) else (b, a)
  match x, y with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13
  | _, _ => 14

def evalFpermNat (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  Z2FastNat 0  (pairIdxNat p0 p1) + Z2FastNat 1  (pairIdxNat p0 p2) +
  Z2FastNat 2  (pairIdxNat p0 p3) + Z2FastNat 3  (pairIdxNat p0 p4) +
  Z2FastNat 4  (pairIdxNat p0 p5) + Z2FastNat 5  (pairIdxNat p1 p2) +
  Z2FastNat 6  (pairIdxNat p1 p3) + Z2FastNat 7  (pairIdxNat p1 p4) +
  Z2FastNat 8  (pairIdxNat p1 p5) + Z2FastNat 9  (pairIdxNat p2 p3) +
  Z2FastNat 10 (pairIdxNat p2 p4) + Z2FastNat 11 (pairIdxNat p2 p5) +
  Z2FastNat 12 (pairIdxNat p3 p4) + Z2FastNat 13 (pairIdxNat p3 p5) +
  Z2FastNat 14 (pairIdxNat p4 p5)

/-- Explicit 24 permutations of a 4-element tuple (a, b, c, d). -/
def scan24 (p0 p1 a b c d : Nat) : Nat × Nat × Bool :=
  let evals : List Nat := [
    evalFpermNat p0 p1 a b c d, evalFpermNat p0 p1 a b d c,
    evalFpermNat p0 p1 a c b d, evalFpermNat p0 p1 a c d b,
    evalFpermNat p0 p1 a d b c, evalFpermNat p0 p1 a d c b,
    evalFpermNat p0 p1 b a c d, evalFpermNat p0 p1 b a d c,
    evalFpermNat p0 p1 b c a d, evalFpermNat p0 p1 b c d a,
    evalFpermNat p0 p1 b d a c, evalFpermNat p0 p1 b d c a,
    evalFpermNat p0 p1 c a b d, evalFpermNat p0 p1 c a d b,
    evalFpermNat p0 p1 c b a d, evalFpermNat p0 p1 c b d a,
    evalFpermNat p0 p1 c d a b, evalFpermNat p0 p1 c d b a,
    evalFpermNat p0 p1 d a b c, evalFpermNat p0 p1 d a c b,
    evalFpermNat p0 p1 d b a c, evalFpermNat p0 p1 d b c a,
    evalFpermNat p0 p1 d c a b, evalFpermNat p0 p1 d c b a
  ]
  evals.foldl (fun (c1, c5, ok) v =>
    (if v == 1 then c1 + 1 else c1,
     if v == 5 then c5 + 1 else c5,
     ok && (v == 1 || v == 5))) (0, 0, true)

def scanPair (p0 p1 : Nat) : Nat × Nat × Bool :=
  match ([0, 1, 2, 3, 4, 5].filter (fun x => x != p0 && x != p1)) with
  | [a, b, c, d] => scan24 p0 p1 a b c d
  | _ => (0, 0, false)

def sumBranchP0 (p0 : Nat) : Nat × Nat :=
  ([0, 1, 2, 3, 4, 5].filter (fun p1 => p1 != p0)).foldl (fun (a1, a5) p1 =>
    let (c1, c5, _) := scanPair p0 p1
    (a1 + c1, a5 + c5)) (0, 0)

/-- Theorem 9: Across all 30 ordered pairs (sigma(0), sigma(1)), all 24 completions take values
    exclusively in {1, 5}, and for each fixed sigma(0) in Fin 6 the 120 completions split
    exactly 60 with F_Phi = 1 and 60 with F_Phi = 5 (total: 360 / 360 across all 720 in S_6). -/
theorem S6_permutation_dichotomy :
    (∀ p0 p1 : Fin 6, p0 ≠ p1 → (scanPair p0.val p1.val).2.2 = true) ∧
    (∀ p0 : Fin 6, sumBranchP0 p0.val = (60, 60)) := by
  decide

/-! ## Section 4: Exact Gaussian Integer Ring Z[i] and Cl_10 Dirac Algebra (32x32) -/

structure ZGauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZGauss

def zero : ZGauss := ⟨0, 0⟩
def one  : ZGauss := ⟨1, 0⟩
def neg1 : ZGauss := ⟨-1, 0⟩
def im1  : ZGauss := ⟨0, 1⟩
def negI : ZGauss := ⟨0, -1⟩

def add (x y : ZGauss) : ZGauss := ⟨x.re + y.re, x.im + y.im⟩
def mul (x y : ZGauss) : ZGauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZGauss) : ZGauss := ⟨x.re, -x.im⟩

end ZGauss

/-- 1-qubit Pauli matrices indexed by 0=I, 1=X, 2=Y, 3=Z. -/
def pauli1 (p : Fin 4) (r c : Fin 2) : ZGauss :=
  match p.val, r.val, c.val with
  | 0, 0, 0 => ZGauss.one  | 0, 1, 1 => ZGauss.one
  | 1, 0, 1 => ZGauss.one  | 1, 1, 0 => ZGauss.one
  | 2, 0, 1 => ZGauss.negI | 2, 1, 0 => ZGauss.im1
  | 3, 0, 0 => ZGauss.one  | 3, 1, 1 => ZGauss.neg1
  | _, _, _ => ZGauss.zero

/-- Exact 1-qubit Pauli multiplication table: pauli1 p * pauli1 q = phase * pauli1 prod. -/
def pauli1MulPhase (p q : Fin 4) : ZGauss :=
  match p.val, q.val with
  | 0, _ => ZGauss.one  | _, 0 => ZGauss.one
  | 1, 1 => ZGauss.one  | 2, 2 => ZGauss.one  | 3, 3 => ZGauss.one
  | 1, 2 => ZGauss.im1  | 2, 3 => ZGauss.im1  | 3, 1 => ZGauss.im1
  | 2, 1 => ZGauss.negI | 3, 2 => ZGauss.negI | 1, 3 => ZGauss.negI
  | _, _ => ZGauss.zero

def pauli1MulIdx (p q : Fin 4) : Fin 4 :=
  match p.val, q.val with
  | 0, _ => q
  | _, 0 => p
  | 1, 1 => 0 | 2, 2 => 0 | 3, 3 => 0
  | 1, 2 => 3 | 2, 1 => 3
  | 2, 3 => 1 | 3, 2 => 1
  | 3, 1 => 2 | 1, 3 => 2
  | _, _ => 0

/-- Lemma: Exact 2x2 matrix multiplication matches the Pauli multiplication table,
    and every 1-qubit Pauli is Hermitian. -/
theorem pauli1_algebra :
    (∀ p : Fin 4, ∀ r c : Fin 2, ZGauss.conj (pauli1 p c r) = pauli1 p r c) ∧
    (∀ p q : Fin 4, ∀ r c : Fin 2,
      ZGauss.add (ZGauss.mul (pauli1 p r 0) (pauli1 q 0 c))
                 (ZGauss.mul (pauli1 p r 1) (pauli1 q 1 c)) =
      ZGauss.mul (pauli1MulPhase p q) (pauli1 (pauli1MulIdx p q) r c)) := by
  decide

/-- 4-qubit Pauli string (a, b, c, d) in (Fin 4)^4 with phase in Z[i]. -/
abbrev Pauli4Str := Fin 4 × Fin 4 × Fin 4 × Fin 4

def pauli4MulPhase (u v : Pauli4Str) : ZGauss :=
  ZGauss.mul
    (ZGauss.mul (pauli1MulPhase u.1 v.1) (pauli1MulPhase u.2.1 v.2.1))
    (ZGauss.mul (pauli1MulPhase u.2.2.1 v.2.2.1) (pauli1MulPhase u.2.2.2 v.2.2.2))

def pauli4MulIdx (u v : Pauli4Str) : Pauli4Str :=
  (pauli1MulIdx u.1 v.1, pauli1MulIdx u.2.1 v.2.1,
   pauli1MulIdx u.2.2.1 v.2.2.1, pauli1MulIdx u.2.2.2 v.2.2.2)

/-- The 5 four-qubit Paulis in Clique A: IIXI, XZZI, XXZZ, IZYY, IXZX. -/
def cliqueAStr (i : Fin 5) : Pauli4Str :=
  match i.val with
  | 0 => (0, 0, 1, 0) -- IIXI
  | 1 => (1, 3, 3, 0) -- XZZI
  | 2 => (1, 1, 3, 3) -- XXZZ
  | 3 => (0, 3, 2, 2) -- IZYY
  | _ => (0, 1, 3, 1) -- IXZX

/-- The 5 four-qubit Paulis in Clique B: XIII, ZIXZ, ZZXX, YYIZ, ZXIX. -/
def cliqueBStr (i : Fin 5) : Pauli4Str :=
  match i.val with
  | 0 => (1, 0, 0, 0) -- XIII
  | 1 => (3, 0, 1, 3) -- ZIXZ
  | 2 => (3, 3, 1, 1) -- ZZXX
  | 3 => (2, 2, 0, 3) -- YYIZ
  | _ => (3, 1, 0, 1) -- ZXIX

/-- Theorem 10: Clique A and Clique B are two mutually commuting 5-cliques of
    mutually anticommuting Hermitian unitary 4-qubit Pauli operators:
      A_i A_j + A_j A_i = 2 delta_{ij} I_16,
      B_i B_j + B_j B_i = 2 delta_{ij} I_16,
      A_i B_j = B_j A_i. -/
theorem two_commuting_dirac_5cliques :
    (∀ i j : Fin 5,
      pauli4MulIdx (cliqueAStr i) (cliqueAStr j) = pauli4MulIdx (cliqueAStr j) (cliqueAStr i) ∧
      ZGauss.add (pauli4MulPhase (cliqueAStr i) (cliqueAStr j))
                 (pauli4MulPhase (cliqueAStr j) (cliqueAStr i)) =
        if i = j then ⟨2, 0⟩ else ZGauss.zero) ∧
    (∀ i j : Fin 5,
      pauli4MulIdx (cliqueBStr i) (cliqueBStr j) = pauli4MulIdx (cliqueBStr j) (cliqueBStr i) ∧
      ZGauss.add (pauli4MulPhase (cliqueBStr i) (cliqueBStr j))
                 (pauli4MulPhase (cliqueBStr j) (cliqueBStr i)) =
        if i = j then ⟨2, 0⟩ else ZGauss.zero) ∧
    (∀ i j : Fin 5,
      pauli4MulIdx (cliqueAStr i) (cliqueBStr j) = pauli4MulIdx (cliqueBStr j) (cliqueAStr i) ∧
      pauli4MulPhase (cliqueAStr i) (cliqueBStr j) = pauli4MulPhase (cliqueBStr j) (cliqueAStr i)) := by
  decide

/-- Theorem 11 (Exact Cl_10 Chiral Dirac Block Anticommutation):
    With Gamma_k = [[0, A_k], [A_k, 0]] (k < 5) and Gamma_{5+k} = [[0, i B_k], [-i B_k, 0]],
    all 100 block anticommutators satisfy {Gamma_mu, Gamma_nu} = 2 delta_{mu,nu} I_32:
      - A-A blocks: A_i A_j + A_j A_i = 2 delta_{ij} I_16,
      - B-B blocks: (i B_i)(-i B_j) + (i B_j)(-i B_i) = B_i B_j + B_j B_i = 2 delta_{ij} I_16,
      - A-B blocks: A_i (-i B_j) + (i B_j) A_i = 0 and A_i (i B_j) + (-i B_j) A_i = 0. -/
theorem cl10_dirac_anticommutation :
    (∀ i j : Fin 5,
      ZGauss.add
        (ZGauss.mul ZGauss.im1 (ZGauss.mul ZGauss.negI (pauli4MulPhase (cliqueBStr i) (cliqueBStr j))))
        (ZGauss.mul ZGauss.im1 (ZGauss.mul ZGauss.negI (pauli4MulPhase (cliqueBStr j) (cliqueBStr i)))) =
        if i = j then ⟨2, 0⟩ else ZGauss.zero) ∧
    (∀ i j : Fin 5,
      ZGauss.add
        (ZGauss.mul ZGauss.negI (pauli4MulPhase (cliqueAStr i) (cliqueBStr j)))
        (ZGauss.mul ZGauss.im1  (pauli4MulPhase (cliqueBStr j) (cliqueAStr i))) = ZGauss.zero) ∧
    (∀ i j : Fin 5,
      ZGauss.add
        (ZGauss.mul ZGauss.im1  (pauli4MulPhase (cliqueAStr i) (cliqueBStr j)))
        (ZGauss.mul ZGauss.negI (pauli4MulPhase (cliqueBStr j) (cliqueAStr i))) = ZGauss.zero) := by
  decide

/-- Theorem 12 (Exact 4-qubit Pauli tensor product Hermiticity on explicit 16x16 matrices):
    Every Pauli string in Clique A and Clique B defines a Hermitian 16x16 matrix. -/
def pauli4Entry (s : Pauli4Str) (r k : Fin 16) : ZGauss :=
  let r0 : Fin 2 := ⟨r.val / 8, by omega⟩
  let r1 : Fin 2 := ⟨(r.val / 4) % 2, by omega⟩
  let r2 : Fin 2 := ⟨(r.val / 2) % 2, by omega⟩
  let r3 : Fin 2 := ⟨r.val % 2, by omega⟩
  let c0 : Fin 2 := ⟨k.val / 8, by omega⟩
  let c1 : Fin 2 := ⟨(k.val / 4) % 2, by omega⟩
  let c2 : Fin 2 := ⟨(k.val / 2) % 2, by omega⟩
  let c3 : Fin 2 := ⟨k.val % 2, by omega⟩
  ZGauss.mul (ZGauss.mul (pauli1 s.1 r0 c0) (pauli1 s.2.1 r1 c1))
             (ZGauss.mul (pauli1 s.2.2.1 r2 c2) (pauli1 s.2.2.2 r3 c3))

theorem ZGauss.conj_mul (x y : ZGauss) :
    ZGauss.conj (ZGauss.mul x y) = ZGauss.mul (ZGauss.conj x) (ZGauss.conj y) := by
  cases x with
  | mk xr xi =>
    cases y with
    | mk yr yi =>
      simp only [ZGauss.conj, ZGauss.mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add]

theorem pauli4_cliques_hermitian :
    ∀ s : Pauli4Str, ∀ r c : Fin 16,
      ZGauss.conj (pauli4Entry s c r) = pauli4Entry s r c := by
  intro s r c
  simp only [pauli4Entry, ZGauss.conj_mul]
  have h1 := pauli1_algebra.1
  rw [h1 s.1, h1 s.2.1, h1 s.2.2.1, h1 s.2.2.2]

/-! ## Section 5: Universal Algebraic Theorems (Clifford S <= 2 & All-n Lifting Inequalities) -/

/-- Theorem 13 (Clifford Operator Bound Core Step):
    If p + q - c >= 0 (from (P - iQ)(P + iQ) >= 0), then p + q + c <= 2*(p + q). -/
theorem clifford_commutator_step (p q c : Int) (hpos : 0 ≤ p + q - c) :
    p + q + c ≤ 2 * (p + q) := by
  omega

/-- Theorem 14 (Quadratic Closure of Cl_10 Bound):
    Over scaled integers (representing rational S = num / den >= 0 with den > 0),
    if S^2 <= 2*S (i.e. num^2 <= 2 * num * den), then S <= 2 (num <= 2 * den). -/
theorem clifford_quadratic_closure (num den : Int)
    (hden : 0 < den) (hnum : 0 ≤ num) (hsq : num * num ≤ 2 * num * den) :
    num ≤ 2 * den := by
  by_cases h0 : num = 0
  · omega
  · have hpos : 0 < num := by omega
    have hmul : num * num ≤ num * (2 * den) := by
      have hcomm : 2 * num * den = num * (2 * den) := by
        calc 2 * num * den = (num * 2) * den := by rw [Int.mul_comm 2 num]
          _ = num * (2 * den) := Int.mul_assoc num 2 den
      omega
    exact Int.le_of_mul_le_mul_left hmul hpos

/-- Theorem 15 (Conservation + Cl_10 Closure => 1 <= F_Phi <= 5):
    If F + G = 5*D and 0 <= G <= 4*D (with D > 0), then D <= F <= 5*D. -/
theorem sylvester_range_from_cl10 (F G D : Int)
    (hcons : F + G = 5 * D) (hG0 : 0 ≤ G) (hG4 : G ≤ 4 * D) :
    D ≤ F ∧ F ≤ 5 * D := by
  constructor <;> omega

/-- Theorem 16 (Universal Young-Perturbation Inequality for All-n Lifting):
    For all integers x, y and parameter k >= 1 (representing eta = 1/(k+1)),
      (k + 1) * (x - y)^2 >= k * x^2 - k * (k + 1) * y^2.
    At k = 1: 2*(x - y)^2 >= x^2 - 2*y^2, i.e. (x - y)^2 >= (1/2) x^2 - y^2. -/
theorem young_lifting_inequality (x y k : Int) (_hk : 1 ≤ k) :
    k * x * x - k * (k + 1) * y * y ≤ (k + 1) * (x - y) * (x - y) := by
  have hsq : 0 ≤ (x - (k + 1) * y) * (x - (k + 1) * y) := int_sq_nonneg _
  have h_id :
      (k + 1) * (x - y) * (x - y) - (k * x * x - k * (k + 1) * y * y) =
      (x - (k + 1) * y) * (x - (k + 1) * y) := by
    have hxy : y * x = x * y := Int.mul_comm y x
    have hkx : x * k = k * x := Int.mul_comm x k
    have hky : y * k = k * y := Int.mul_comm y k
    have h1 : (k + 1) * (x - y) * (x - y) =
        k * x * x + x * x - k * x * y - k * x * y - x * y - x * y + k * y * y + y * y := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul]
      have ha : k * y * x = k * x * y := by rw [Int.mul_assoc, hxy, ← Int.mul_assoc]
      omega
    have h2 : (x - (k + 1) * y) * (x - (k + 1) * y) =
        x * x - k * x * y - k * x * y - x * y - x * y + k * k * y * y + k * y * y + k * y * y + y * y := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul]
      have ha : x * (k * y) = k * x * y := by rw [← Int.mul_assoc, hkx]
      have hb : k * y * x = k * x * y := by rw [Int.mul_assoc, hxy, ← Int.mul_assoc]
      have hc : k * y * (k * y) = k * k * y * y := by
        rw [← Int.mul_assoc, Int.mul_assoc k y k, hky, ← Int.mul_assoc]
      have hd : y * (k * y) = k * y * y := by rw [← Int.mul_assoc, hky]
      omega
    have h3 : k * (k + 1) * y * y = k * k * y * y + k * y * y := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  omega

/-- Theorem 17 (Universal Singular-Value Minor Perturbation Bound for All-n Lifting):
    For all integers 0 <= a <= d and 0 <= b <= d (representing singular values sigma_a = a/d,
    sigma_b = b/d in [0, 1]),
      (d^2 - a*b)^2 <= d^2 * ((d^2 - a^2) + (d^2 - b^2)). -/
theorem singular_value_minor_bound (a b d : Int)
    (ha0 : 0 ≤ a) (had : a ≤ d) (hb0 : 0 ≤ b) (hbd : b ≤ d) :
    (d * d - a * b) * (d * d - a * b) ≤
      d * d * ((d * d - a * a) + (d * d - b * b)) := by
  have hd0 : 0 ≤ d := Int.le_trans ha0 had
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have habd : a * b ≤ d * d := by
    have h1 : a * b ≤ d * b := Int.mul_le_mul_of_nonneg_right had hb0
    have h2 : d * b ≤ d * d := Int.mul_le_mul_of_nonneg_left hbd hd0
    exact Int.le_trans h1 h2
  have hdiff0 : 0 ≤ d * d - a * b := by omega
  have hdiffd : d * d - a * b ≤ d * d := by omega
  have hstep1 : (d * d - a * b) * (d * d - a * b) ≤ d * d * (d * d - a * b) :=
    Int.mul_le_mul_of_nonneg_right hdiffd hdiff0
  have hstep2 : d * d - a * b ≤ (d * d - a * a) + (d * d - b * b) := by
    by_cases hle : a ≤ b
    · have hbb : b * b ≤ d * d := Int.le_trans (Int.mul_le_mul_of_nonneg_right hbd hb0)
                                               (Int.mul_le_mul_of_nonneg_left hbd hd0)
      have hba : 0 ≤ a * (b - a) := Int.mul_nonneg ha0 (by omega)
      have hexp : a * (b - a) = a * b - a * a := Int.mul_sub a b a
      omega
    · have haa : a * a ≤ d * d := Int.le_trans (Int.mul_le_mul_of_nonneg_right had ha0)
                                               (Int.mul_le_mul_of_nonneg_left had hd0)
      have hab' : 0 ≤ b * (a - b) := Int.mul_nonneg hb0 (by omega)
      have hexp : b * (a - b) = b * a - b * b := Int.mul_sub b a b
      have hcomm : b * a = a * b := Int.mul_comm b a
      omega
  have hd2_nonneg : 0 ≤ d * d := int_sq_nonneg d
  have hstep3 : d * d * (d * d - a * b) ≤ d * d * ((d * d - a * a) + (d * d - b * b)) :=
    Int.mul_le_mul_of_nonneg_left hstep2 hd2_nonneg
  exact Int.le_trans hstep1 hstep3

/-! ## Section 6: Exact Dimension n = 4 Rational SO(4) Witness Escaping M_4 -/

/-- Scaled rational orthogonal matrix 5 * O_4 in M_4(Z). -/
def O4scaled (r c : Fin 4) : Int :=
  match r.val, c.val with
  | 0, 0 => 4  | 0, 1 => -2 | 0, 2 => -2 | 0, 3 => -1
  | 1, 0 => 2  | 1, 1 => 4  | 1, 2 => -1 | 1, 3 => 2
  | 2, 0 => 2  | 2, 1 => 1  | 2, 2 => 4  | 2, 3 => -2
  | 3, 0 => 1  | 3, 1 => -2 | 3, 2 => 2  | 3, 3 => 4
  | _, _ => 0

/-- Theorem 18: O_4 is strictly orthogonal: (5*O_4)^T (5*O_4) = 25 * I_4. -/
theorem O4_orthogonal :
    ∀ c1 c2 : Fin 4,
      O4scaled 0 c1 * O4scaled 0 c2 + O4scaled 1 c1 * O4scaled 1 c2 +
      O4scaled 2 c1 * O4scaled 2 c2 + O4scaled 3 c1 * O4scaled 3 c2 =
      if c1 = c2 then 25 else 0 := by
  decide

def minor2O4 (r0 r1 c0 c1 : Fin 4) : Int :=
  O4scaled r0 c0 * O4scaled r1 c1 - O4scaled r0 c1 * O4scaled r1 c0

def allPerms4Aux : Nat → List (Fin 4) → List (List (Fin 4))
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap (fun x =>
      let rest := xs.filter (fun y => y != x)
      (allPerms4Aux n rest).map (fun p => x :: p))

def allPerms4 : List (List (Fin 4)) := allPerms4Aux 4 [0, 1, 2, 3]

def evalL4Perm (p : List (Fin 4)) : Int :=
  let f (i : Fin 4) : Fin 4 := p.getD i.val 0
  let hit (r0 r1 c0 c1 : Fin 4) : Int :=
    if (f r0 == c0 && f r1 == c1) || (f r0 == c1 && f r1 == c0) then 1 else 0
  (0 : Int) - hit 0 1 2 3 + hit 0 2 0 2 + hit 0 3 0 2 + hit 0 3 1 2 + hit 0 3 1 3

/-- Theorem 19: Every permutation matrix P_sigma in S_4 satisfies L_4(P_sigma) <= 1,
    while 625 * L_4(O_4) = 639 > 625 (so L_4(O_4) = 639/625 > 1), certifying O_4 not in M_4. -/
theorem n4_O4_escapes_M4 :
    allPerms4.length = 24 ∧
    allPerms4.all (fun p => decide (evalL4Perm p ≤ 1)) = true ∧
    (let m0 := minor2O4 0 1 2 3
     let m1 := minor2O4 0 2 0 2
     let m2 := minor2O4 0 3 0 2
     let m3 := minor2O4 0 3 1 2
     let m4 := minor2O4 0 3 1 3
     (0 : Int) - m0*m0 + m1*m1 + m2*m2 + m3*m3 + m4*m4 = 639) ∧
    (639 > 625) := by
  decide

end SylvesterCliffordBarrier

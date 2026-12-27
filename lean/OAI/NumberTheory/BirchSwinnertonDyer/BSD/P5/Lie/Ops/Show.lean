module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter
open scoped ENNReal

variable {p : Nat.Primes} (O : Ops p)

/-- A summable reference cost at precision `n`. -/
def trialCost (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ)+1)^2)⁻¹

/-- Image is small modulo `p^n` (on integral chart inputs). -/
def FSmall (n : ℕ) {a b : Type} (X : Matrix a b O.F) : Prop :=
  O.FI (((p.val : ℚ)^n)⁻¹ • X)

section

variable {R S : Type*} [Ring R] [Ring S] (ι : Type)

/-- Bundle a scalar as a diagonal matrix (classical equality on the indices). -/
def parcel (r : R) : Matrix ι ι R := by
  classical
  exact Matrix.diagonal (fun _ => r)


variable {ι} {κ : Type}

lemma parcel_apply [DecidableEq ι] (r : R) (i j : ι) :
    parcel ι r i j = if i = j then r else 0 := by
  by_cases h : i = j <;> simp [parcel, h]

lemma parcel_eq_scalar [DecidableEq ι] [Fintype ι] (r : R) :
    parcel ι r = Matrix.scalar ι r := by
  ext i j
  rw [parcel_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

lemma parcel_map (r : R) (φ : R →+* S) :
    (parcel ι r).map φ = parcel ι (φ r) := by
  classical
  ext i j
  rw [Matrix.map_apply, parcel_apply, parcel_apply, apply_ite φ, map_zero]

lemma Rm_parcel (r : O.A) : O.Rm (parcel ι r) = parcel ι (O.ar r) :=
  parcel_map r O.ar

lemma Fm_parcel (r : O.A) : O.Fm (parcel ι r) = parcel ι (O.af r) :=
  parcel_map r O.af

lemma parcel_mem {u : Subring R} {r : R} (hr : r ∈ u) : Entries u (parcel ι r) := by
  classical
  intro i j
  rw [parcel_apply]
  split
  · exact hr
  · exact u.zero_mem

lemma parcel_nsmul (r : R) (n : ℕ) :
    parcel ι (n • r) = n • parcel ι r := by
  classical
  ext i j
  simp only [parcel_apply, Matrix.smul_apply, smul_ite, smul_zero]


variable [Fintype ι]

lemma parcel_mul (r : R) (T : Matrix ι κ R) (i : ι) (k : κ) :
    (parcel ι r * T) i k = r * T i k := by
  classical
  rw [parcel_eq_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma mul_parcel (r : R) (T : Matrix κ ι R) (k : κ) (i : ι) :
    (T * parcel ι r) k i = T k i * r := by
  classical
  rw [parcel_eq_scalar, Matrix.scalar_apply, Matrix.mul_diagonal]

end

/-- Cost allowance ε_n. -/
def flake (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(Real.log n ^ 3)))

variable {x y : Type} [Fintype x] [Fintype y]
variable (E : Matrix x x O.A) (cp : Matrix y x O.F) (cr : Matrix y x O.R)

/--
`E`: idempotent presenting a Lie quotient.
`cp`, `cr`: local coordinate matrices on that summand, at p and infinity.
`k`: fixed loss (Bézout identity for p^k).
`d`: polylog degree in the log radius estimates.
`h`: number of pairs.
`n`: precision. -/
structure Show (k d h n : ℕ) where
  X : Fin h → Matrix x y O.A
  f : Fin h → O.A
  L : Fin h → O.F
  aiX (i) : O.AI (X i)
  aif (i) : f i ∈ O.ai
  fiL (i) : L i ∈ O.fi
  proj (i) : E * X i = X i
  approx (i) : O.FI (cp * O.Fm (X i) - parcel y (O.af (f i))) ∧
    O.len (cp * O.Fm (X i) - parcel y (O.af (f i))) n ≤ flake n
  centralE (i) : Commute (parcel x (O.af (f i))) (O.Fm E)
  central (i) : cp * parcel x (O.af (f i)) = parcel y (O.af (f i)) * cp
  growX (i) : O.cost (O.Rm (X i)) (polylog d n) ≤ flake n
  growx (i) : O.cost (O.Rm (parcel x (f i))) (polylog d n) ≤ flake n
  growy (i) : O.cost (O.Rm (parcel y (f i))) (polylog d n) ≤ flake n
  growUnit (i) : O.cost (O.Rm (parcel Unit (f i))) (polylog d n) ≤ flake n
  close (i) : O.cost (cr * O.Rm (X i) - O.Rm (parcel y (f i))) (-n) ≤ flake n
  sum_L : ∑ i, L i * O.af (f i) = (p.val : O.F) ^ k

section
variable {O E cp cr}

/-- Required cross commutations. -/
def Show.Cross {k d h n : ℕ} (T S : O.Show E cp cr k d h n) : Prop :=
  ∀ i j, Commute (T.f i) (S.f j) ∧ Commute (T.L i) (O.af (S.f j))

end

/-- Trial criterion for Lie descent. -/
def Teams : Prop :=
  ∃ k d h : ℕ, 0 < h ∧ ∀ᶠ n in atTop,
    ∃ t : ℕ → O.Show E cp cr k d h n, Pairwise (fun a b => (t a).Cross (t b))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

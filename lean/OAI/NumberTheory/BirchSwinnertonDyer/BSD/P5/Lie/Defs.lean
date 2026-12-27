module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal

universe u v w z


/-- The division order for simultaneous approximation. -/
def mord (p : Nat.Primes) (n : ℕ) : ℕ := p.val ^ (n ^ 2)

theorem mord_pos (p : Nat.Primes) (n : ℕ) : 0 < mord p n :=
  pow_pos p.prop.pos _

instance (p : Nat.Primes) (n : ℕ) : NeZero (mord p n) := ⟨(mord_pos p n).ne'⟩

-- Independent universes for the operator types.
/-- Operator rings and cost/length measurements. `A` is rational arithmetic,
`F` its rational tower target at `p`, `R` its real target. -/
structure Ops (p : Nat.Primes) where
  A : Type u
  F : Type v
  R : Type w
  [ringA : Ring A]
  [ringF : Ring F]
  [ringR : Ring R]
  [ratA : Algebra ℚ A]
  [ratF : Algebra ℚ F]
  [ratR : Algebra ℚ R]
  [realR : Algebra ℝ R]
  /-- Integral arithmetic operators -/
  ai : Subring A
  /-- Integral tower operators -/
  fi : Subring F
  af : A →+* F
  ar : A →+* R
  /-- Cost of getting radius ≤ `exp t` on unit ball. -/
  cost {a b : Type} [Finite a] [Finite b] (X : Matrix a b R) (t : ℝ) : ℝ≥0∞
  /-- Length of image modulo `p ^ k` (behavior arbitrary for nonintegral inputs). -/
  len {a b : Type} [Finite a] [Finite b] (X : Matrix a b F) (k : ℕ) : ℝ≥0∞
  /-- Archimedean rank of closed image. -/
  rank {a b : Type} [Finite a] [Finite b] (X : Matrix a b R) : ℝ≥0∞

attribute [instance] Ops.ringA Ops.ringF Ops.ringR Ops.ratA Ops.ratF Ops.ratR Ops.realR

/-- Entrywise membership predicate on matrices, for support and integrality. -/
def Entries {R : Type*} (s : Set R) {a b : Type} (X : Matrix a b R) : Prop :=
  ∀ i j, X i j ∈ s

/-- The family has a common positive-integer denominator. -/
def Clear {R : Type*} [Ring R] (s : Subring R) {I : Type*} {a b : I → Type}
    (X : ∀ i, Matrix (a i) (b i) R) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ i, Entries (s : Set R) (d • X i)

namespace Ops

variable {p : Nat.Primes} (O : Ops p) {a b : Type}

/-- Integral arithmetic matrix. -/
abbrev AI (X : Matrix a b O.A) : Prop := Entries (O.ai : Set O.A) X

/-- Integral tower matrix. -/
abbrev FI (X : Matrix a b O.F) : Prop := Entries (O.fi : Set O.F) X

/-- Matrix realization in `O.R`, additive-map wrapper. -/
def Rm : Matrix a b O.A →+ Matrix a b O.R :=
  O.ar.toAddMonoidHom.mapMatrix

@[simp] theorem Rm_apply (X : Matrix a b O.A) (i : a) (j : b) :
    O.Rm X i j = O.ar (X i j) := rfl

@[simp] theorem Rm_one [DecidableEq a] :
    O.Rm (1 : Matrix a a O.A) = 1 :=
  Matrix.map_one O.ar (map_zero _) (map_one _)

@[simp] theorem Rm_mul [Fintype b] {c : Type} (X : Matrix a b O.A) (Y : Matrix b c O.A) :
    O.Rm (X * Y) = O.Rm X * O.Rm Y :=
  Matrix.map_mul (f := O.ar)

@[simp] theorem Rm_rat_smul (r : ℚ) (X : Matrix a b O.A) :
    O.Rm (r • X) = r • O.Rm X := map_rat_smul ..

/-- Matrix realization in `O.F`, additive-map wrapper. -/
def Fm : Matrix a b O.A →+ Matrix a b O.F :=
  O.af.toAddMonoidHom.mapMatrix

@[simp] theorem Fm_apply (X : Matrix a b O.A) (i : a) (j : b) :
    O.Fm X i j = O.af (X i j) := rfl

@[simp] theorem Fm_one [DecidableEq a] :
    O.Fm (1 : Matrix a a O.A) = 1 :=
  Matrix.map_one O.af (map_zero _) (map_one _)

@[simp] theorem Fm_mul [Fintype b] {c : Type} (X : Matrix a b O.A) (Y : Matrix b c O.A) :
    O.Fm (X * Y) = O.Fm X * O.Fm Y :=
  Matrix.map_mul (f := O.af)

@[simp] theorem Fm_rat_smul (r : ℚ) (X : Matrix a b O.A) :
    O.Fm (r • X) = r • O.Fm X := map_rat_smul ..

/-- Geometric inversion property on a fixed support at `p`. -/
def Stable (s : Subalgebra ℚ O.F) : Prop :=
  ∀ {k : Type} [Fintype k] [DecidableEq k] (X : Matrix k k O.F),
    O.FI X → Entries s X →
    ∃ Y, O.FI Y ∧ Entries s Y ∧ Y * (1 + p.val • X) = 1 ∧ (1 + p.val • X) * Y = 1


/-- Matrix with rows zero or standard basis vectors. -/
def Wiring [DecidableEq b] (X : Matrix a b O.R) : Prop :=
  ∀ i, (∀ j, X i j = 0) ∨ ∃ k, ∀ j, X i j = if j = k then 1 else 0

end Ops

namespace Ops

variable {p : Nat.Primes}

/-- Package of cost and length laws for the approximation argument. -/
class Laws (O : Ops p) : Prop where
  af_inj : Function.Injective O.af
  ar_inj : Function.Injective O.ar
  fi_unit (n : ℕ) : ¬ p.val ∣ n → (n : ℚ)⁻¹ • (1 : O.F) ∈ O.fi
  stable_top : O.Stable ⊤
  af_ai {x} : x ∈ O.ai → O.af x ∈ O.fi
  cost_mono {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) {s t} :
    s ≤ t → O.cost X t ≤ O.cost X s
  cost_zero {a b : Type} [Finite a] [Finite b] (t) :
    O.cost (0 : Matrix a b O.R) t = 0
  cost_neg {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) (t) :
    O.cost (-X) t = O.cost X t
  cost_smul {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) {t s r : ℝ} :
    |r| * Real.exp t ≤ Real.exp s → O.cost (r • X) s ≤ O.cost X t

  cost_add {a b : Type} [Finite a] [Finite b] (X Y : Matrix a b O.R) {r s t} :
    Real.exp s + Real.exp t ≤ Real.exp r →
    O.cost (X + Y) r ≤ O.cost X s + O.cost Y t
  cost_mul {a b c : Type} [Finite a] [Fintype b] [Finite c]
    (X : Matrix a b O.R) (Y : Matrix b c O.R) (s t) :
    O.cost (X * Y) (s + t) ≤ O.cost X s + O.cost Y t
  cost_wire {a b : Type} [Finite a] [Finite b] [DecidableEq b]
    {X : Matrix a b O.R} : O.Wiring X → O.cost X 0 = 0
  len_mono {a b : Type} [Finite a] [Finite b] {X : Matrix a b O.F} (h : O.FI X) :
    Monotone (O.len X)
  len_pow {a b : Type} [Finite a] [Finite b] {X : Matrix a b O.F} (h : O.FI X) (k : ℕ) :
    O.len ((p.val ^ k : ℕ) • X) k = 0
  len_neg {a b : Type} [Finite a] [Finite b] {X : Matrix a b O.F} (h : O.FI X) (k) :
    O.len (-X) k = O.len X k
  len_add {a b : Type} [Finite a] [Finite b] {X Y : Matrix a b O.F}
    (h : O.FI X) (h' : O.FI Y) (k) : O.len (X + Y) k ≤ O.len X k + O.len Y k
  len_mul {a b c : Type} [Finite a] [Fintype b] [Finite c]
    {X : Matrix a b O.F} {Y : Matrix b c O.F} (h : O.FI X) (h' : O.FI Y) (k) :
    O.len (X * Y) k ≤ min (O.len X k) (O.len Y k)

  rank_nsmul {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R)
    {d : ℕ} (hd : 0 < d) : O.rank (d • X) = O.rank X
  cost_shrink {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R)
    (t r : ℝ) :
    O.cost X (t - r) ≤ O.cost X t + O.rank X * ENNReal.ofReal (1+r)
  /-- Rank bound by shrinking a ball in the closed image via lifting,
  rounding and short-vector vanishing. -/
  rank_round {a b : Type} [Finite a] [Finite b] {X : Matrix a b O.A} (h : O.AI X)
    (k : ℕ) (s t : ℝ)
    (hst : (Real.exp s + 1) * Real.exp t < (p.val : ℝ) ^ k) :
    O.rank (O.Rm X) * ENNReal.ofReal s ≤ O.len (O.Fm X) k + O.cost (O.Rm X) t

end Ops

def Negligible {I : Type*} (n : I → ℕ) (cost : I → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in comap n atTop,
    cost i ≤ ENNReal.ofReal (Real.exp (-c * Real.log (n i) ^ 4))

namespace Ops

variable {p : Nat.Primes} (O : Ops p)
variable {I : Type*}

section arch
variable (n : I → ℕ) {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  (X : ∀ i, Matrix (a i) (b i) O.R)


/-- The polylog of degree d, as log radius. -/
def polylog (d n : ℕ) : ℝ := Real.log n ^ d

/-- The log radius on the unit ball is at most polylog at negligible cost. -/
def Cheap : Prop :=
  ∃ d : ℕ, Negligible n (fun i ↦ O.cost (X i) (polylog d (n i)))

def Tiny : Prop :=
  ∃ c : ℝ, 0 < c ∧ Negligible n (fun i ↦ O.cost (X i) (-c * (n i : ℝ) ^ 2))

/-- Weaker polynomial bound (on log radius) allowing e.g. a polynomial in `p^(n²)`
terms in summing tame errors. -/
def Heavy : Prop :=
  ∃ k : ℕ, Negligible n (fun i ↦ O.cost (X i) ((n i : ℝ) ^ k))

/-- Arbitrarily good approximate vanishing; sufficient to absorb any Heavy factors.
Obtained in the arithmetic case by shrinking at negligible rank.
An arithmetic family with one denominator which is Tiny is automatically Ultra. -/
def Ultra : Prop :=
  ∀ k : ℕ, Negligible n (fun i ↦ O.cost (X i) (-((n i : ℝ) ^ k)))

end arch

variable {a b : I → Type}

/-- A common arithmetic denominator (in particular also a tower denominator). -/
abbrev AClear (X : ∀ i, Matrix (a i) (b i) O.A) : Prop :=
  Clear O.ai X

/-- A common tower denominator. -/
abbrev PClear (X : ∀ i, Matrix (a i) (b i) O.F) : Prop :=
  Clear O.fi X


/-- Vanishing modulo `p^(n²)` after fixed clearing.

This implies a negligible-length comparison (`Cong.brief`). -/
def Cong (n : I → ℕ) (X : ∀ i, Matrix (a i) (b i) O.F) : Prop :=
  O.PClear (fun i ↦ (mord p (n i) : ℚ)⁻¹ • X i)

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

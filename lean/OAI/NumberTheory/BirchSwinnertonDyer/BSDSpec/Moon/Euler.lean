module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Order

/-!
# Pole data for Euler products over closed points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}}

/-- Euler data: multiset of reciprocal roots at each closed point. -/
abbrev Factors (X : Scheme.{0}) := CP X → Multiset ℂ

/-- Inverse local factor. -/
def invLocal (Λ : Factors X) (x : CP X) (s : ℂ) : ℂ :=
  ((Λ x).map fun z => 1 - z * (x.q : ℂ) ^ (-s)).prod

/-- Expected boundary of absolute convergence in weight w. -/
def edge (X : Scheme.{0}) (w : ℕ) : ℝ :=
  (dim X : ℝ) + (w : ℝ) / 2

/--
* Absolute convergence on `s.re > edge X w`.
* Zero-free meromorphic continuation on `s.re > edge X w - 1/2`.
* Pole orders there given by `m`, a function supported on the boundary line.

We specify the continuation as `1/F`.
-/
def HasOrders (Λ : Factors X) (w : ℕ) (m : ℂ → ℕ) : Prop :=
  (∀ s : ℂ, s.re ≠ edge X w → m s = 0) ∧
  ∃ F : ℂ → ℂ,
    (∀ s : ℂ, edge X w - 1/2 < s.re →
      AnalyticAt ℂ F s ∧ analyticOrderAt F s = m s) ∧
    (∀ s : ℂ, edge X w < s.re →
      Summable (fun x => ‖(invLocal Λ x s)⁻¹ - 1‖) ∧
      HasProd (fun x => (invLocal Λ x s)⁻¹) (F s)⁻¹)

/-- Bounded rank and size. -/
structure Tame (Λ : Factors X) (a : ℝ) : Prop where
  bound : ∃ N, ∀ x, (Λ x).card ≤ N
  norm_le : ∀ x, ∀ z ∈ Λ x, ‖z‖ ≤ (x.q : ℝ) ^ a

/-- Equality of reciprocal roots on some common dense open. -/
def Match (Λ : Factors X) (Λ' : Factors Y) : Prop :=
  ∃ (W : Scheme.{0}) (i : W ⟶ X) (j : W ⟶ Y),
    IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      ∀ (t : CP W) (x : CP X) (y : CP Y), i t = x → j t = y → Λ x = Λ' y

/-- Independence goal: Euler data satisfying the weight bounds and agreeing
on some common dense open have the very same pole orders (if both continue). -/
def Independence : Prop :=
  ∀ (X Y : Scheme.{0}) [FiniteTypeZ X] [FiniteTypeZ Y]
    [IrreducibleSpace X] [IrreducibleSpace Y]
    (Λ : Factors X) (Λ' : Factors Y) (w : ℕ)
    (m m' : ℂ → ℕ),
    Tame Λ ((w : ℝ) / 2) → Tame Λ' ((w : ℝ) / 2) →
    Match Λ Λ' →
    HasOrders Λ w m → HasOrders Λ' w m' →
    dim X = dim Y ∧ m = m'

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

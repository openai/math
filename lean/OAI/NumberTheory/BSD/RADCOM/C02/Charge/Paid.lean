module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Spin
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Spin
open OAI.NumberTheory.HeckeWeil.G

variable {K : Type} [Field K]

/-- Matrix-graph atom. High columns may have a tail on low rows.
Charge size exponent b times fraction m of high columns.
The additive constant in the exponent just allows harmless small
temperatures. -/
structure Shear {A : frame} (M : Tape.WeightPlan) (x : Spin A K) (m b : ℝ) where
  valid : x.Valid
  high (y : Y) : A y → Bool
  score (y i) : x.score y i = if high y i then 1 else 0
  diag (y i) : x.mat y i i = 1
  mask (y i j) : i ≠ j → x.mat y i j ≠ 0 → high y i = false ∧ high y j = true
  integral (y i j) : IsIntegral ℤ (x.mat y i j)
  mass (y) : (Fintype.card {i // high y i} : ℝ) = Fintype.card (A y) * m
  mass_nonneg : 0 ≤ m
  bound : ∃ C : ℝ, ∀ y i j (σ : K →+* ℂ),
    ‖σ (x.mat y i j)‖ ≤ Real.exp (y.t * U M y.n * b + C)
  nonneg : 0 ≤ b

inductive Paid (M : Tape.WeightPlan) : {A : frame} → ℝ → Spin A K → Prop
  | light {A} {x : Spin A K} : x.Light → Paid M 0 x
  | tensor {A B} {f g} {x : Spin A K} {y : Spin B K} :
      Paid M f x → Paid M g y → Paid M (f + g) (x.tensor y)
  | dilate {A} {f} {x : Spin A K} :
      Paid M f x → ∀ {c}, 0 ≤ c → Paid M (c * f) (x.dilate c)
  | shear {A} {x : Spin A K} {m b} :
      x.Shear M m b → Paid M (m * b) x

variable {M : Tape.WeightPlan} {A : frame} {x : Spin A K} {f : ℝ}

theorem Paid.valid (h : x.Paid M f) : x.Valid := by
  induction h with
  | light h => exact h.toValid
  | tensor _ _ hi hj => exact hi.tensor hj
  | dilate _ _ hi => exact hi.dilate _
  | shear h => exact h.valid

theorem Paid.nonneg (h : x.Paid M f) : 0 ≤ f := by
  induction h with
  | light => exact le_refl _
  | tensor _ _ hi hj => exact add_nonneg hi hj
  | dilate _ hc hi => exact mul_nonneg hc hi
  | shear h => exact mul_nonneg h.mass_nonneg h.nonneg

end OAI.NumberTheory.BSD.RADCOM.CT.Spin

module

public import OAI.NumberTheory.Langlands.LFuncBasic

/-!
# The weight in the local zero count
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Complex

variable {K : Type} [Field K] [NumberField K]

/-- Log analytic conductor, at height `T`. -/
def countWeight (D : EulerData K) (T : ℝ) : ℝ :=
  Real.log D.conductor + (D.shifts.map fun μ ↦ Real.log (2 + ‖μ + I * T‖)).sum

/-- Bounds for uniform zero-counting. -/
structure CountParams (D : EulerData K) (b : ℝ → ℕ) : Prop where
  conductor_ge_one : 1 ≤ D.conductor
  shifts_nonneg : ∀ μ ∈ D.shifts, 0 ≤ μ.re
  pole_le : ∀ s : Finset ℝ, ∑ τ ∈ s, b τ ≤ D.shifts.card

end OAI.NumberTheory.Langlands.EulerData

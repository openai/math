module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open MeasureTheory

/-- Log-exp price at wall J. -/
def voice (μ : Measure ℝ) (J : ℝ) : ℝ :=
  J * Real.log (∫ z, Real.exp (z / J) ∂μ)

end OAI.NumberTheory.BSD.C02

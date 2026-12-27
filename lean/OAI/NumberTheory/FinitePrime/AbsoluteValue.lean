module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import OAI.NumberTheory.FinitePrime.Basic

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.FinitePrime

variable {K : Type*} [Field K] [NumberField K] (v : FinitePrime K)

/-- The absolute value extending the p-adic absolute value on ℚ. -/
def normalizedAbs (x : K) : ℝ :=
  (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (v.localDegree : ℝ)⁻¹

end OAI.NumberTheory.FinitePrime

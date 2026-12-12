module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic root discriminant -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

/-- The logarithmic root discriminant. -/
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

variable (K : Type*) [Field K] [NumberField K]

lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end OAI.NumberTheory.ABC

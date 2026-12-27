module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spreads.Impl

/-!
# Smooth proper spreads
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

/-- Spread theorem. -/
theorem smooth_proper_spreads : SpreadGoal := by
  exact Spreads.result

theorem spread_away : AwayGoal := by
  exact Descent.away

theorem approx_pull : ApproxGoal := by
  exact Descent.approx

theorem specialize_cohomology : SpecializeGoal := by
  exact Spreads.specialize

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

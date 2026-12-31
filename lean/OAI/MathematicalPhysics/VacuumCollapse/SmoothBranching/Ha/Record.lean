module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHaBasic

/-!
# Elementary dictionary interfaces

We approximate settings profiles by ones given by elementary formulas over rationals
(and the period parameter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false
public section

/-- Predicate for a setup at period P having an elementary description
that allows subsequent finite execution. -/
class Recorder where
  Recordable : ℝ → Setup → Prop

export Recorder (Recordable)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

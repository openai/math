module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Elementary dictionary interfaces

We approximate settings profiles by ones given by elementary formulas over rationals
(and the period parameter).
-/

set_option autoImplicit false
public section

open SmoothBranching

/-- Predicate for a setup at period P having an elementary description
that allows subsequent finite execution. -/
class Recorder where
  Recordable : ℝ → Setup → Prop

export Recorder (Recordable)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootPlan

/-!
# Plan of the selected environment

The plan is exactly the one determined by the CPU design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

public section

open Ultra

class CorePlan [CoreSeed] [BootPlan] : Prop where
  plan : Ev (CoreSeed.env.plan = BootPlan.plan)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

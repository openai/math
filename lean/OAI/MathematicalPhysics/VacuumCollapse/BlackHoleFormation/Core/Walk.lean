module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup

/-!
For strict attachment we need only a walk through strict stations,
not access at pin degeneracy. The station metrics along the walk will
guide the rolling splice back to the anchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.Attach

/-- Access by strict stations to the anchor. -/
public class ExitAccess [Setup] : Prop where
  walk : ∃ r : Cal.Root, r.g = Setup.g ∧ Cal.Walk Setup.z Setup.p r Setup.anchor

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

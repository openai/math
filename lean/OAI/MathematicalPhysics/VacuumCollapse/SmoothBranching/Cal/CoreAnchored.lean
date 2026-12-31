module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Anchor

/-!
# Anchor of the selected environment

This is for attachment, at the end of the route back from launch geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

public section

open Ultra

class CoreAnchored [CoreSeed] : Prop where
  anchored : Ev (Attach.Anchored CoreSeed.env.zone CoreSeed.env.farm.anchor)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

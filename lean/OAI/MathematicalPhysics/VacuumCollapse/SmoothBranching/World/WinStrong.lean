module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong

/-!
# Strong variant: workspace conclusion

Supplement to `World.FinishAPI` for the boost topology.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Filter

class WinStrong [LaunchMode] [Worlds] : Prop where
  success : LaunchMode.strong = true →
    ∀ᶠ n in atTop, Sky.Strong (Worlds.w n).h (Worlds.w n).P (Worlds.w n).D

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

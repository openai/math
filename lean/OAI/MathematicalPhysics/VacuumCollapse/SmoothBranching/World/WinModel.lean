module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Stronger regularity on model-AF data: workspace conclusion

As in `WinStrong`, but with the result applying regardless of launch mode,
on data beyond a threshold and which are model AF.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Filter

class WinModel [Run] [Worlds] : Prop where
  success : ∀ᶠ n in atTop, (Run.d n).ModelAF →
    Sky.Strong (Worlds.w n).h (Worlds.w n).P (Worlds.w n).D

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

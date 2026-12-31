module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot

/-!
# The selected round-screen pilot

Part of the reflecting proof (ADS chapters R, Q and G), for the joint
construction on a fixed block.

See ADS `path`. On the first visit to the compact/exterior junction one
does not need radiation from the outer problem; stationary data suffice.
The round-screen pilot chosen already at this stage is the one delivered
to the pump construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Data crossing from stationary to wave construction. -/
class Beacon [Request] [Design] [Block] where
  pilot : Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

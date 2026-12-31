module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon

/-!
# The pilot meets the scale and regularity requirements
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section

/-- The chosen pilot has spin bounded below and width within budget,
in addition to the vacuum, decay, symmetry and regularity conditions. -/
class BeaconOK [Request] [Design] [Block] [Screen.Beacon] : Prop where
  worthy : Screen.Beacon.pilot.Worthy

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

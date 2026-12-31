module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon

/-!
# Aurora's matching with the pilot
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc AxK Screen
open scoped Matrix

variable [Request] [Design] [Block] [Aurora] [Beacon]

/-- Healthy pilot; matching the band in round polar variables. -/
class OK : Prop where
  pilot : Beacon.pilot.Good
  mass : Reads Beacon.pilot.mass Aurora.mass
  gap : Beacon.pilot.width = width
  spin : ExactPrice T.sVal Beacon.pilot.spin
  weather : Tide.Weather Beacon.pilot (s 260) T.sVal
  match_round (x : KV 4) : port x ∈ yard → 3 + 5 * Aurora.gap ≤ x 2 →
    round x = (polarJac x)ᵀ * Beacon.pilot.g (polar x) * polarJac x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora

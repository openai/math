module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue

/-!
# Off-axis guarantee

An additional guarantee for disk entry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc Stage Silo Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]

/-- Positive levels on a disk are bounded away from the axis. -/
class Axis [Script] : Prop where
  disk [Zoom] [Desk] [Desk.Compact] [Scenario] :
    hall.lane ≠ .main → ∀ x, 0 < hall.level x → x 1 ^ 2 + x 2 ^ 2 ∈ Set.Icc 4 16

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

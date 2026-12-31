module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue

/-!
# Clearance at larger scaled radius

A region particularly for optical applications (compare ADS
`roptic`); see also `Entry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc Stage Stage.Scenario Silo
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]

attribute [local instance] Scenario.calendar

/-- The main lane spatial test region includes this band reaching
just past scaled radius one. -/
class Edge [Script] : Prop where
  scan [Zoom] [Desk] [Desk.Compact] [Scenario] :
    hall.lane = .main →
    ∀ x, hall.R x ∈ Set.Icc 0.095 1.01 → hall.Scan (slip 0).X 0.005 x
  depth [Zoom] [Desk] [Desk.Compact] [Scenario] :
    hall.lane = .main →
    ∀ x, 0.088 ≤ hall.R x → hall.d ^ s 630 < hall.level x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

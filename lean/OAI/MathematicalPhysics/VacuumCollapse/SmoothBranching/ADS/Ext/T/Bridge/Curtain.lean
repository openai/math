module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn

/-!
# Waste sector through time
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Stage.Scenario Silo Room.Station Glide

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [Backdrop] [Vista] [Script]

attribute [local instance] Scenario.calendar

class Curtain : Prop where
  sector [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane = .main → Sector Scenario.mag ann nowOff point.ground
  resources [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane = .main → Resources (Calendar.dw * s 579.75) Scenario.ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

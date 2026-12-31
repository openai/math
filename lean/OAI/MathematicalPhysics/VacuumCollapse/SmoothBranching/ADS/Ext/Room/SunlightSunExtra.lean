module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory

/-!
# Upper starting field sharpness also outside working shell
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Stage Stage.Scenario Silo Harbor

variable [Request] [Design] [Forecast] [Block] [Script]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Vista]

class SunExtra : Prop where
  extra [Zoom] [Desk] [Desk.Compact] [Scenario] (hl : lane = .main) (v x)
    (hx : 0.075 ≤ (AxK.srad x - 3) / scenario.s) :
    Hol (Function.uncurry sun) (disc (Relay.feeSpace scenario.dw) (v,x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning

/-!
# Combining near and far renewal proposals

A simple superposition; see separately for budgets and for compatibility
of the regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Stage D.Tail

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

class Blend [TrayBed] [CapeHands] [Room.Far] [MixBed] : Prop where
  formula [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    MixBed.g v x = CapeHands.g v x + Room.Far.g v x - TrayBed.g v x
  disk [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : Scenario.lane ≠ .main) (v x) :
    MixBed.g v x = CapeHands.g v x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

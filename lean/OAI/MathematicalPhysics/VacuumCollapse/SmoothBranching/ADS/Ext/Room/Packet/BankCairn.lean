module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency

/-!
# Funds vocabulary: coupon

For using the relay geometry for the calculations in ADS `rell`, `rattach`.
The coupon puts the relevant year-data of a packet together (one or
two copies as appropriate) in a format also used to describe regions
and estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

def coupon (p : Packet) (k : Case) (dw : ℝ) : Relay.Coupon :=
  ⟨p.brochure k .now, p.brochure k .ahead, p.pair, dw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet

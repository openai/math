module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDawn

/-!
# Quiet budget at dawn
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [T.Glide.Early]

/-- Quiet budget at dawn (`dawnNom`). -/
class DawnHub : Prop where
  budget : Foundation (Dawn.slip .main) dawnHallK dawnVenueK (repair dawnHall.ann dawnVenue)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

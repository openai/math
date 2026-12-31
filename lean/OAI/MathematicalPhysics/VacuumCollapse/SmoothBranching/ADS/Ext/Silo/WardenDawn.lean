module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# First nomination for preparation on the main lane
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [T.Glide.Early]

def dawnNom : Cloth K :=
  repairK dawnHallK.ann dawnVenueK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

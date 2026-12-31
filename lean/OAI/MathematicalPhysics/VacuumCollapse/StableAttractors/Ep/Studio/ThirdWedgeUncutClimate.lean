module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutClimateGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI

/-!
# Laying in pose geometry on the epoch filter
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

public section
noncomputable section

open Wedge Cyl Source

theorem climate : Usually Climate :=
  (((station_bounds.and slowForward).and rims).and
    ((station_good.and station_period).and (rates_good.and rates_κ))).mono
    fun ⟨⟨⟨_a, b⟩, c⟩, ⟨d, e⟩, f, g⟩ => ⟨b, c, d, e, f, g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

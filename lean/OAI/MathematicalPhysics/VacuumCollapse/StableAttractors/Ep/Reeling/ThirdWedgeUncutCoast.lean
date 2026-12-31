module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReeling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutClimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.AtlasAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI

-- internal

/-!
# Epoch setup for reeling estimates

Lets us prove the estimates without the (heavy) existence inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling

set_option autoImplicit false

open Studio Ribbon Wedge

public theorem coast : Usually (∀ [Ladder], Coast) := /-impl-/ by
  refine ((climate.and workshop).and Kit.atlas).mono ?_
  rintro e ⟨⟨c, w⟩, a⟩ l
  exact ⟨w, a⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling

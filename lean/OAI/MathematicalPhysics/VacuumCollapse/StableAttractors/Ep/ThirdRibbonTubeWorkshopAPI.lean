module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDelivery

-- internal

/-!
# Tube builder estimates, API

This and other facades keep the public interface small; also allow
using results without building long dependency chains (shadow mode).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section

/-- Apply the tube builder to eligible plots. -/
theorem workshop : Usually Workshop := /-impl-/
  Deck.via_salon (fun h => h.workshop)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

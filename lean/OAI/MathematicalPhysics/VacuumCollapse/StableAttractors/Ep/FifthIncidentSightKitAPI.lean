module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdgeAPI

-- internal

/-!
# Sight geometry API

Small facade for users not needing EdgeAPI or its extra imports.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

theorem sightKit : Usually SightKit := /-impl-/ by
  filter_upwards [edgeKit] with e h
  exact @EdgeKit.toSightKit e h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPencil

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stylus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI

-- internal

/-!
# Local change API

The estimates of Pencil for typical epochs.
Via Stylus.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

theorem pencil : Usually Pencil := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : ProbeGeometry := demand% probeGeometry
    have : FilmKit := demand% filmKit
    exact Stylus.pencil

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

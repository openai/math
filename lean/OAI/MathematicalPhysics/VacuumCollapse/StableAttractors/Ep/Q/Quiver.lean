module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver.EdgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.GeometryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketGapAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI

-- internal

/-!
# Probe geometry and edge phase-space recovery

Closure of the modules on real phase geometry (`GeometryAPI`)
and edge reading symbol (`EdgeAPI`). Here we put together all
the ingredients, including the low-jet argument (from
`gap_bound`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Tactic.Generic

open Packet Fifth -- internal

public theorem geometry : Usually Geometry := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : ProbeGeometry := demand% probeGeometry
    have : FlightFilm := demand% flightFilm
    exact phase_geometry

public theorem Edge.recovery : Usually Edge.Recovery := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Quiver.QuiverStock :=
      ⟨demand% probeGeometry, demand% photoExtra, demand% flightFilm,
        demand% lfKit, demand% resetKit⟩
    have bound := demand% gap_bound
    intro h i hh hm
    obtain ⟨f, hf⟩ := Quiver.drift_exists hh hm
    exact (bound h i f hh hf).mono (by norm_num)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

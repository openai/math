module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.RetKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Sharp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTiltAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI

-- internal

/-!
# Retarded conormal waves

Proof of the single-shot retarded-wave milestone. Here we gather
the needed epoch assumptions. See `RetKit` for the statement,
`Coat` and `Sharp` for the final steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

/-- Retarded launch: actual wave bounds, calibration and comparison. -/
theorem retKit : Usually RetKit := /-impl-/ by
  generic ep =>
    have : Ladder := demand% ladder
    have : Ep.FlightFilm := demand% Ep.flightFilm
    have : Ep.ProbeGeometry := demand% Ep.probeGeometry
    have : Ep.PhotoExtra := demand% Ep.photoExtra
    have : Ep.TiltKit := demand% Ep.tiltKit
    have : Ep.SightKit := demand% Ep.sightKit
    have : Ep.PrintKit := demand% Ep.printKit
    have : Ep.BurstKit := demand% Ep.burstKit
    have : Ep.ToneKit := demand% Ep.toneKit
    have : Ep.FaceKit := demand% Ep.faceKit

    have : ShortRoutes := by
      refine ⟨fun c t z hx hm ht => ?_⟩
      have f := (Ep.PhotoExtra.route c.sender 0 t z hx hm ht).1
      exact ⟨f.flows, f.drift⟩
    have axis : Ep.AxisDirected pole := by
      unfold Ep.AxisDirected
      simp only [norm_pole, inv_one, one_smul]
      exact tendsto_const_nhds
    have : Anchor := {
      valid c := Ep.FlightFilm.print_valid c.sender (w := vertex) Scale.Bd.zero axis
      row c := Ep.FilmKit.data.mono fun h => h.row _ _ _ _
    }
    exact {
      base := Shot.undercoat
      coat := Shot.glaze
      tune hq _ _ hk _ hb _ hv i _ hx := hq.tune_out hk hb hv i hx
      scalar hq := hq.scalar_mag
      scene_good := scene_ok
      drive := standard_drive
      line := line_arc
    }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

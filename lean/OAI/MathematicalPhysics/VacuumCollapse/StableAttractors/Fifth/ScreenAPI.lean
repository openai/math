module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenReprise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Broadcast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPDEKit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Cell.Focal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.RetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTiltAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendRadiation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentRecenterAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI

-- internal

/-!
# Screen theorem

From the single-mode theorem (`PlateKit` in `Focal`) via calibration
(`Picard`) and superposition (`Broadcast`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

private theorem kits : Usually (ScreenKit ∧ RepriseKit) := by
  generic[20] e =>
    have : Ladder := demand% ladder
    have : Ep.ProbeGeometry := demand% Ep.probeGeometry
    have : Ep.PrintKit := demand% Ep.printKit
    -- Single mode.
    have : Screen.RetKit := demand% Screen.retKit
    have : Ep.FlightFilm := demand% Ep.flightFilm
    have : Ep.FaceKit := demand% Ep.faceKit
    have : Ep.TiltKit := demand% Ep.tiltKit
    have : Ep.SightKit := demand% Ep.sightKit
    have : Ep.ResetKit := demand% Ep.resetKit
    have : Screen.PlateKit := Screen.Cell.kit (demand% Ep.cleanKit)
    -- Superposition.
    have : Ep.ToneKit := demand% Ep.toneKit
    have : Ep.Recenter := demand% Ep.recenter
    have : Ep.GleamKit := demand% Ep.gleamKit
    have : Ep.PDEKit := demand% Ep.pdeKit
    exact ⟨Screen.result, Screen.reprise⟩

-- end internal

/-- Calibrated radiation from printing screens. -/
public theorem screenKit : Usually ScreenKit := /-impl-/
  kits.mono And.left

/-- Additional estimates for the slice symbols. -/
public theorem repriseKit : Usually RepriseKit := /-impl-/
  kits.mono And.right

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

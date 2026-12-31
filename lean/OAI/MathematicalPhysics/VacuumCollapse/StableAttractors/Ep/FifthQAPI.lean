module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseQMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQSense

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Stitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Detection -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Reduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI

-- internal

/-!
# Probes work

Assemble the dark probe contracts from the
single-session proofs (`Q.Render` and `Q.Detection`), assembly
lemmas (`Q.Reduction`), `Q.Quiver`, and other inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- Valid aiming parameters at both launches in each probe. -/
public theorem aimQ_valid :
    Usually (∀ (P : ℋ Probe) (prev : ℋ Bool), Aim.Valid (aimQ P prev) .Q) := /-impl-/
  probeGeometry.mono fun _ => Q.aims

-- begin internal

namespace Q
open scoped Tactic.Generic

theorem prepared : Usually Sharp := by
  generic ep =>
    obtain ⟨c, _, h⟩ := demand% ink_good
    exact {
      toGeometry := demand% geometry
      toProbeGeometry := demand% probeGeometry
      film := demand% flightFilm
      toScreenKit := demand% screenKit
      toRepriseKit := demand% repriseKit
      rim := demand% rims
      inkTime := h.mono fun g => g.window false
      toResetKit := demand% resetKit
      print := demand% printKit
      clean := demand% cleanKit
    }

theorem facts : Usually Reduction.Facts := by
  generic ep =>
    have : Ladder := demand% ladder
    have : Sharp := demand% prepared
    have : GatePatches := demand% gatePatches
    have hb := demand% board_detect
    have : Sensor := demand% sensor_ok
    have : Listen := ⟨fun P i =>
      (GatePatches.patch i (hb.mono fun h => ((h _).mpr ⟨P, rfl⟩).1)).toSolid⟩
    exact {
      ladder := inferInstance
      wedges := Ready.rim
      photo := inferInstance
      space := demand% sensorSpace
      sensor := inferInstance
      screen := inferInstance
      stitch := demand% Del.stitch
      lf := demand% lfKit
      flight := rough
      dark := dark_ok
    }

end Q

-- end internal

/-- Dark probes work: the wave contract. -/
public theorem qMoves : Usually QMoves := /-impl-/
  Q.facts.mono fun _ => Q.Reduction.moves

/-- Dark probes work: the measurement contract. -/
public theorem senseQ : Usually SenseQ := /-impl-/
  (Q.facts.and Q.Edge.recovery).mono fun ⟨_, h⟩ => Q.Reduction.sense h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

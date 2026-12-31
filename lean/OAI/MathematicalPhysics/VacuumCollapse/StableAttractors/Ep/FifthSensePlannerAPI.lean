module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSenseSharp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Static planner: assembly

Combine `Infer` (calibration from triple comparisons),
the Q sensing contract (`SenseQ`, for measurements of triples and edges), and
the static construction (`Sharp`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

/-- For suitable parameters, our planner meets both guarantees. -/
public theorem samplePlan : Usually SamplePlan := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have c := demand% cleanKit
    have _ := demand% resetKit
    have _ := demand% senseQ
    -- Set up the inference from quiet triple probes.
    have _ := demand% probeGeometry
    have _ := demand% Fifth.screenKit
    have : Infer.Kit := {
      toPhoto := inferInstance
      toPrintKit := demand% printKit
      toSightKit := demand% sightKit
      toFaceKit := demand% faceKit
    }
    have rep (a : Fin 3) :=
      Fifth.ScreenKit.report ((demand% aimQ_valid) (.triple a (fun _ => 0)) false)
    have R : Infer.Radius := ⟨fun a => (rep a).offset, fun a => (rep a).radius⟩
    exact PlanProof.result c fun i h hh hu =>
      Infer.infer_sz R i h hh (SenseQ.triple i h hh hu)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

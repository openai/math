module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.FaceImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPlantProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusCodeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- end internal

/-!
# Generic calibration kit

Assembly from `FaceImpl`. This module also wires up the single-beam inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

theorem optics : Usually Incident.Optics := by
  generic e =>
    exact ⟨demand% edgeKit, demand% flashKit, demand% flashInputs, demand% printers,
      demand% printTwist, demand% beamOK, demand% patchKit, demand% printedLaw,
      demand% bus_code, demand% probeGeometry⟩

-- end internal

public theorem faceKit : Usually FaceKit := /-impl-/ by
  filter_upwards [Incident.tables_ready, optics, printKit] with _ h a b
  exact h a b

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

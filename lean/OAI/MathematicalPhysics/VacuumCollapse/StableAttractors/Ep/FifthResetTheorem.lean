module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat.BusBeatAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusMetadata -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBareProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetLead -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Reset, detector and sensor theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

-- begin internal

open Fifth Fifth.Bus in
private theorem reset_suite : Usually (ResetOK ∧ DetectorOK ∧ Sensor) := by
  generic[13] e =>
    have : Ladder := demand% ladder
    have : Standing :=
      ⟨demand% designed, demand% Beat.operations, demand% scatterLaw,
        demand% splitGood, demand% bareTwist, demand% Token.active⟩
    have : BeamOK := demand% beamOK
    have : ProbeGeometry := demand% probeGeometry
    have : GatePatches := demand% gatePatches
    have : DetectorRecords := demand% detectorRecords
    have : Detune := demand% detune
    have : InsertionLaw := demand% insertionLaw
    exact ⟨Bus.resetOK, Detector.detectorOK, Bus.sensor Reset.principal.lead⟩

-- end internal

/-- Reset and screened transport laws. -/
theorem reset_ok : Usually ResetOK := /-impl-/
  reset_suite.mono (fun h => h.1)

/-- Detector activation and readout. -/
theorem detector_ok : Usually DetectorOK := /-impl-/
  reset_suite.mono (fun h => h.2.1)

/-- External sensor laws, including leading response. -/
theorem sensor_ok : Usually Sensor := /-impl-/
  reset_suite.mono (fun h => h.2.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

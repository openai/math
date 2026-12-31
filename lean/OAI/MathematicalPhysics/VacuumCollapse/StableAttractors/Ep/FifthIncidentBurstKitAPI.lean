module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentToneKit
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.BurstImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.ToneImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentDampingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentRecenterAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendRadiation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilmAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI

-- end internal

/-!
# Generic burst kit

Assembly from `ToneImpl`, `BurstImpl`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public theorem toneKit : Usually ToneKit := /-impl-/ by
  filter_upwards [ladder, gleamKit, printKit, probeGeometry] with _ _ _ _ _
  exact Incident.tone_done

public theorem burstKit : Usually BurstKit := /-impl-/ by
  filter_upwards [optics, printKit, recenter, brushKit, toneKit,
    ladder, damping, cleanKit, filmKit, faceKit] with _ o p r b t _ _ kit _ _
  have : Incident.Facilities := ⟨o, p, r, b, t⟩
  exact Incident.Assembly.bursts kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstallation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPDEKit

-- internal

/-! # Beam at generic epoch -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section

open scoped Tactic.Generic

/-- All setup for the beam results. -/
theorem beamOK : Usually BeamOK := /-impl-/ by
  generic ep =>
    exact {
      toLadder := demand% ladder
      toDesigned := demand% designed
      toSceneOK := demand% sceneOK
      conditions := {
        rim := demand% rims
        book := demand% lowBook
        delivery := demand% goodDelivery
        fir := demand% tunedFIR
        carrierOK := demand% carrierOK
        pde := demand% pdeKit } }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

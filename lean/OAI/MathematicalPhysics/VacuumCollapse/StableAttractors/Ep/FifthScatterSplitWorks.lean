module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterStraps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterRailAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI

-- internal

/-!
# Assembly of the splitter estimates and common geometry hypotheses
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

namespace Truss
open scoped Tactic.Generic
open Fifth

theorem splitWorks : Usually (Rigged ∧ RailLaw) := by
  generic ep =>
    have : GateBases := demand% gateBases
    have r : Rigged := {
      toBeamOK := demand% beamOK
      toGoodDucts := demand% goodDucts
      toGatePatches := demand% gatePatches
      toGateInterfaces := demand% gateInterfaces
      toTxAccurateAll := demand% txAccurateAll
      synced := ⟨_, GateBases.time⟩ }
    exact ⟨r, Rigged.railLaw⟩

end Truss

-- end internal

public theorem splitGood : Usually SplitGood := /-impl-/ by
  apply Usually.mono Truss.splitWorks
  rintro ep ⟨_, _⟩
  exact Truss.split

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

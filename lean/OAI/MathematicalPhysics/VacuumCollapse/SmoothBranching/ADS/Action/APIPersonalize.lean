module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIEuler

/-!
# Testing the relative action against smooth perturbations

Personalized force for a configuration with bounded extracted values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro MeasureTheory

class PersonalizeAPI [RawKit] : Prop where
  var [Period] [StagePt] [KitPt] (h : Background pump)
    {v} (hv : Fits 1 v) {z} (hz : CRep (projectPhase v) z)
    (hb : MemLp z ⊤ cylVol) {w} (hw : Fits 1 w) :
    rawVar (induced z v) v w = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

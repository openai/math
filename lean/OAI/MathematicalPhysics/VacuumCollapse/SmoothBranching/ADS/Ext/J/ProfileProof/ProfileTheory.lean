module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.SlotLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.WidthLaws

/-!
# Profile toolkit provider

Guide to internal files:

* `Foundation`: basic calculus, L, Einstein current, impedance.
* `Site`: coordinates.
* `WidthLaws`: geometry and prices, width calculus.
* `SlotLaws`: expansions, covariance, slot algebra, joint liftability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

theorem provider
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory]
    [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [WAction.Theory] :
    ProfileTheory where
  live h := ⟨liveLaw h, costLaw h⟩
  rest h := ⟨fieldLaws h, recordLaw h⟩
  coat h := ⟨coatLaw h, clothLaw h⟩
  plane h := ⟨tapeLaw h, siteLaw h, hardLaw h⟩
  stage := stageLaw
  liftsOn_answer := liftsOn_answer

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.ProfileProof.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

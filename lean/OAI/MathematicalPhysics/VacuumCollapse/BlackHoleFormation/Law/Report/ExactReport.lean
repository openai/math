module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactFeatures
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.LawExactSegment

/-!
# Line report
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Report

set_option autoImplicit false

open Physical

class API : Prop where
  result : ∃ U ∈ Backdrop.spinning, ∀ t : Team, t.OK → t.On U →
    ∀ y ∈ t.disk, (t.line y).Features (t.l - t.plan.C y) (t.width y) ∧
      ∀ h ∈ Set.Ioo 0 (t.width y), (t.line y).Bounded h

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Report

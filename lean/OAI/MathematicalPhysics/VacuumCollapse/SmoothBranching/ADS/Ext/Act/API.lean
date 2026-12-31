module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.FolioReady

/-!
# Activation

Step between two static accounts with guest, using the 32
correction passes of the current year. The step spends every
current pen, ready to carry to a new era.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Plate Credit

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

/-- An earning field readable from the static account. -/
def Validates [Zoom] (p : Parcel) (r : Visitor p) (coat : Stock)
    (now : Finset Year.Cell) (o : Shot) : Prop :=
  ∀ v, Credit.Slip p.world (p.ledger r coat now v) (o.bed v) (o.prize v)

class Theory : Prop where
  activate [Zoom] {g : Geography} {p : Parcel} {r : Visitor p} {coat : Stock}
      {o : Shot} {P : Suite K} :
    Brief g p r coat → r.FolioReady → Savings g p o P →
    Validates p r coat p.now o →
    ∃ f Q, Rich g p (Validates p r coat ∅) o P f Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

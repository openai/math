module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

/-- Reference point in the empty word. -/
@[instance_reducible]
def unitPt : Pt (S.X 1) := S.basePt (S.fplus.unitPt S.B)

@[simp] theorem deg_unitPt : S.unitPt.deg = LegTwist.base S.ref := rfl

instance : IsIso S.unitPt.val.hom := by
  unfold unitPt
  rw [val_basePt]
  change IsIso ((S.fplus.unitPt S.B).val.hom ≫ ((Γiso S.base).app _).hom)
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

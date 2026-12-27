module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Slice to all legs. -/
abbrev sliceTxn (x : Wrd I) (l : I → Leg) :
    Txn (𝟭 _) (LegTwist.slice l) (S.slice x l) (S.X x) :=
  Txn.precomp _ _

/-- Refined scalar to empty word. -/
def baseTxn : Txn (𝟭 _) (LegTwist.slice 0) S.mat (S.X 1) :=
  (Txn.ofIso S.base).trans (S.sliceTxn 1 0)

lemma baseTxn_app (d) : S.baseTxn.app d = (Γiso S.base).app d :=
  by
    apply Iso.ext
    change ((Γiso S.base).app _).hom ≫ 𝟙 _ = _
    rw [Category.comp_id]

/-- Refined scalar to empty word on Pt. -/
abbrev basePt (v : Pt S.mat) : Pt (S.X 1) :=
  letI := Vec.pushId (Obj S.P)
  S.baseTxn.pt v

@[simp] lemma deg_basePt (v) :
    (S.basePt v).deg = LegTwist.plain v.deg := rfl

lemma val_basePt (v) :
    (S.basePt v).val = v.val.ap ((Γiso S.base).app _).hom := by
  rw [← baseTxn_app]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

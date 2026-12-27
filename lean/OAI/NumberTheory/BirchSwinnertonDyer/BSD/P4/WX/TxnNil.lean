module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG

/-!
# Slot operations with no cuts
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat _root_.CategoryTheory CategoryTheory

private lemma txn_eq {I I' : Type*} [Finite I] [Finite I'] [LinearOrder I] [LinearOrder I']
    {T T' : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {X : Sh I T A} {Y : Sh I' T' B} {τ : TMap T T'}
    {F : A ⥤ B} [F.Additive] {s t : Txn F τ X Y}
    (h : s.NatRel t (𝟙 _) (𝟙 _)) : t = s := by
  apply Txn.ext; intro a; apply Iso.ext
  simpa only [Γmap_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] using h a

variable {C : Context} {V W : WX C} {g : Glass C.R}

lemma Step.slotTxn_nil (s : V.Step W) {x y}
    (hx : Tray.BlankG ⟨x,[]⟩ g) (hy : Tray.BlankG ⟨y,[]⟩ g)
    (e : s.MatchTray ⟨x,[]⟩ ⟨y,[]⟩) :
    s.slotTxnG hx hy e = s.txnToG g hx.valid e.w :=
  txn_eq (s.slotTxnG_π hx hy e)

lemma Tray.moreSlot_nil (x) (k : g.Over) :
    Tray.moreSlot ⟨x,[]⟩ g k = W.moreX g k x :=
  txn_eq (Tray.moreSlot_π ⟨x,[]⟩ g k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt

/-!
# Compatibility of the action on vectors with slot projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z Z' : Sh K V E}
variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}

@[simp] theorem Txn.qslot_pt {F : C ⥤ D} [Vec.Push F] {τ : TMap T U}
    (S : Txn F τ X Y) (h : S.Descends ps qs) (x : Pt X) :
    (S.qslot h).pt (x.ap (QSlot.π X ps)) = (S.pt x).ap (QSlot.π Y qs) :=
  ((S.natRel_π h).pt x).symm

namespace Stack

variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V}

theorem NatRel.pt {S : Stack μ τ X Y Z} {R : Stack μ τ X' Y' Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {k : Z ⟶ Z'}
    (h : S.NatRel R f g k) (x : Pt X) (y : Pt Y) :
    (S.pt x y).ap k = R.pt (x.ap f) (y.ap g) := by
  simp only [Stack.pt, Stack.vec, Pt.ap]
  rw [← Vec.ap_comp, ← h, Vec.ap_comp, Vec.prod_ap]

@[simp] theorem qslot_pt (S : Stack μ τ X Y Z) (h : S.Descends ps qs ls)
    (x : Pt X) (y : Pt Y) :
    (S.qslot h).pt (x.ap (QSlot.π X ps)) (y.ap (QSlot.π Y qs)) =
      (S.pt x y).ap (QSlot.π Z ls) :=
  ((S.natRel_π h).pt x y).symm

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

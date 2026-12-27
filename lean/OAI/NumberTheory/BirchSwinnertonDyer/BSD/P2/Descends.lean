module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs

/-!
# Descended matrix comparisons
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

variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z Z' : Sh K V E}
variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}

namespace Txn

variable {F : C ⥤ D} {τ : TMap T U} (S : Txn F τ X Y)

/-- There is an induced comparison on the quotient slots. -/
def Descends (ps : List (Cut T)) (qs : List (Cut U)) : Prop :=
  ∃ R : Txn F τ (QSlot X ps) (QSlot Y qs), S.NatRel R (QSlot.π X ps) (QSlot.π Y qs)

def qslot (h : S.Descends ps qs) : Txn F τ (QSlot X ps) (QSlot Y qs) := h.choose

lemma natRel_π (h : S.Descends ps qs) :
    S.NatRel (S.qslot h) (QSlot.π X ps) (QSlot.π Y qs) := h.choose_spec

@[reassoc]
lemma qslot_π (h : S.Descends ps qs) (x : T) :
    F.map ((Γmap (QSlot.π X ps)).app x) ≫ ((S.qslot h).app x).hom =
      (S.app x).hom ≫ (Γmap (QSlot.π Y qs)).app (τ x) :=
  S.natRel_π h x

end Txn


namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V} (S : Stack μ τ X Y Z)

def NatRel (R : Stack μ τ X' Y' Z') (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') : Prop :=
  ∀ x y, μ.map ((Γmap f).app x) ((Γmap g).app y) ≫ (R.app x y).hom =
    (S.app x y).hom ≫ (Γmap k).app (τ x y)

def Descends (ps : List (Cut T)) (qs : List (Cut U)) (ls : List (Cut V)) : Prop :=
  ∃ R : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z ls),
    S.NatRel R (QSlot.π X ps) (QSlot.π Y qs) (QSlot.π Z ls)

def qslot (h : S.Descends ps qs ls) :
    Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z ls) := h.choose

lemma natRel_π (h : S.Descends ps qs ls) :
    S.NatRel (S.qslot h) (QSlot.π X ps) (QSlot.π Y qs) (QSlot.π Z ls) := h.choose_spec

@[reassoc]
lemma qslot_π (h : S.Descends ps qs ls) (x : T) (y : U) :
    μ.map ((Γmap (QSlot.π X ps)).app x) ((Γmap (QSlot.π Y qs)).app y) ≫
        ((S.qslot h).app x y).hom =
      (S.app x y).hom ≫ (Γmap (QSlot.π Z ls)).app (τ x y) :=
  S.natRel_π h x y

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

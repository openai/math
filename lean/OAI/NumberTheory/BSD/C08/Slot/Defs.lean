module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {X Y Z S X' Y' : C.Obj}

namespace Slot

/-- Internal swap for the given factorization of Y. -/
def swapOf (e : X ⊗ₒ S ≅ₒ Y) : X ⊗ₒ Y ⟶ₒ X ⊗ₒ Y :=
  X.id ⊗ₕ e.hom ∘ₒ (X.assoc X S).hom ∘ₒ (X.braid X).hom ⊗ₕ S.id ∘ₒ
    (X.assoc X S).symm.hom ∘ₒ X.id ⊗ₕ e.symm.hom

end Slot

/-- A slot pointing to an X factor inside Y, identified by the endomorphism of
`X ⊗ₒ Y` that swaps the external X with that internal factor. -/
structure Slot (X Y : C.Obj) where
  swap : X ⊗ₒ Y ⟶ₒ X ⊗ₒ Y
  witness : ∃ (S : C.Obj) (e : X ⊗ₒ S ≅ₒ Y), Slot.swapOf e = swap

namespace Slot

theorem swap_injective : Function.Injective (swap : Slot X Y → _)
  | ⟨_,_⟩, ⟨_,_⟩, h => by cases h; rfl

/-- Slot witnessed by the indicated factorization. -/
def of (e : X ⊗ₒ S ≅ₒ Y) : Slot X Y :=
  ⟨swapOf e, S, e, rfl⟩

/-- S is a valid spectator for this slot. -/
def Backed (p : Slot X Y) (S : C.Obj) : Prop :=
  ∃ e : X ⊗ₒ S ≅ₒ Y, of e = p

theorem backed_of (e : X ⊗ₒ S ≅ₒ Y) : (of e).Backed S :=
  ⟨e, rfl⟩

theorem rep (p : Slot X Y) : ∃ (S : C.Obj) (e : X ⊗ₒ S ≅ₒ Y), of e = p := by
  obtain ⟨S,e,h⟩ := p.witness
  exact ⟨S, e, swap_injective h⟩

def iso (e : X ≅ₒ Y) : Slot X Y :=
  of (X.unitRight.trans e)

def id (X : C.Obj) : Slot X X :=
  iso (.refl X)

def unit (X : C.Obj) : Slot C.unit X :=
  of X.unitLeft

def left (X Y : C.Obj) : Slot X (X ⊗ₒ Y) :=
  of (.refl _)

def right (X Y : C.Obj) : Slot Y (X ⊗ₒ Y) :=
  of (Y.braid X)

/-- A choice of spectator; API permits working equivalently with any factorization. -/
def aux (p : Slot X Y) : C.Obj := p.rep.choose

def fac (p : Slot X Y) : X ⊗ₒ p.aux ≅ₒ Y := p.rep.choose_spec.choose

theorem of_fac (p : Slot X Y) : of p.fac = p := p.rep.choose_spec.choose_spec

def compFac {T : C.Obj} (f : Y ⊗ₒ T ≅ₒ Z) (e : X ⊗ₒ S ≅ₒ Y) :
    X ⊗ₒ S ⊗ₒ T ≅ₒ Z :=
  (X.assoc S T).symm.trans ((e.tens (.refl _)).trans f)

/-- Composite slot. -/
def comp (q : Slot Y Z) (p : Slot X Y) : Slot X Z :=
  of (compFac q.fac p.fac)

/-- Regroup two tensor-factor factorizations. -/
def tensFac {T : C.Obj} (e : X ⊗ₒ S ≅ₒ Y) (f : X' ⊗ₒ T ≅ₒ Y') :
    (X ⊗ₒ X') ⊗ₒ S ⊗ₒ T ≅ₒ Y ⊗ₒ Y' :=
  let mid := (X'.assoc S T).symm.trans (((X'.braid S).tens (.refl _)).trans (S.assoc X' T))
  (X.assoc X' _).trans (((Iso.refl X).tens mid).trans ((X.assoc _ _).symm.trans (e.tens f)))

/-- Tensor slot. -/
def tens (p : Slot X Y) (q : Slot X' Y') : Slot (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  of (tensFac p.fac q.fac)

/-- A naturality condition for two slots and maps between domains/codomains. -/
def Square (p : Slot X Y) (q : Slot X' Y') (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') : Prop :=
  f ⊗ₕ g ∘ₒ p.swap = q.swap ∘ₒ f ⊗ₕ g

def facLink (e : X ⊗ₒ S ≅ₒ Y) : S.tensRight.Link X Y := ⟨e⟩

/-- Cylinder of a cut. -/
def cut (p : Slot X Y) : X.Cut → Y.Cut :=
  (facLink p.fac).cut

def linkEnd {C D : Stage} {F : AddFun C D} {X : C.Obj} {x : D.Obj} (l : F.Link X x) :
    (X ⟶ₒ X) →+* (x ⟶ₒ x) := by
  have ha (f g : X ⟶ₒ X) : l.map l (f + g) = l.map l f + l.map l g := by
    unfold AddFun.Link.map
    rw [F.map_add, Hom.add_comp, Hom.comp_add]
  exact {
    toFun := l.map l
    map_one' := by
      change l.map l X.id = x.id
      unfold AddFun.Link.map
      rw [F.map_id, Hom.id_comp]
      exact Hom.ext l.iso.apply_symm_apply
    map_zero' := by simpa using (ha 0 0)
    map_add' := ha
    map_mul' := fun f g => by
      change l.map l (f ∘ₒ g) = l.map l f ∘ₒ l.map l g
      unfold AddFun.Link.map
      rw [F.map_comp]
      refine Hom.ext fun z => ?_
      change l.iso _ = l.iso (F.map f (l.iso.symm (l.iso _)))
      rw [l.iso.symm_apply_apply]
      rfl
  }

/-- Cylinder of an endomorphism. -/
def «end» (p : Slot X Y) : (X ⟶ₒ X) →+* (Y ⟶ₒ Y) :=
  linkEnd (facLink p.fac)

end Slot

namespace AddFun.Link
variable {F : AddFun C D} [F.Monoidal] {x y : D.Obj}

/-- Carry a slot along a monoidal functor. -/
def slot (l : F.Link X x) (m : F.Link Y y) (p : Slot X Y) : Slot x y :=
  Slot.of <| (l.tens (F.root p.aux)).iso.symm.trans ((F.forTensorIso p.fac).trans m.iso)

def relSlot (l : F.Link X x) (m : F.Link Y y) (p : Slot X Y) (q : Slot x y) : Prop :=
  l.slot m p = q

end AddFun.Link

end OAI.NumberTheory.ShaFiniteness.Stage

module

public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Isomorphisms as links

For an isomorphism `e`, use `e.toLink` to transport structure using
the same API as for additive functors. In particular `e.toLink.cut`
acts by mapping cuts through the isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C : Stage} {X Y Z X' Y' : C.Obj}

namespace Obj.Iso
open AddFun

def toLink (e : X ≅ₒ Y) : (AddFun.id C).Link X Y := ⟨e⟩

@[simp] theorem toLink_iso (e : X ≅ₒ Y) : e.toLink.iso = e := rfl

theorem toLink_refl (X : C.Obj) : (refl X).toLink = .id X := rfl

theorem toLink_trans (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    (e.trans f).toLink = f.toLink.comp e.toLink := rfl

@[simp] theorem toLink_cut (e : X ≅ₒ Y) (U : X.Cut) :
    e.toLink.cut U = e.hom.map U := congrArg e.hom.map U.range_incl

theorem rel_map_cut (e : X ≅ₒ Y) (U : X.Cut) : e.toLink.relCut U (e.hom.map U) :=
  e.toLink_cut U

@[simp] theorem toLink_relCut (e : X ≅ₒ Y) (U : X.Cut) (V : Y.Cut) :
    e.toLink.relCut U V ↔ e.hom.map U = V := by simp [Link.relCut]

theorem toLink_map (e : X ≅ₒ X') (d : Y ≅ₒ Y') (f : X ⟶ₒ Y) :
    e.toLink.map d.toLink f = d.hom ∘ₒ f ∘ₒ e.symm.hom := rfl

theorem toLink_relHom (e : X ≅ₒ X') (d : Y ≅ₒ Y') (f : X ⟶ₒ Y) (f' : X' ⟶ₒ Y') :
    e.toLink.relHom d.toLink f f' ↔ Sq e.hom d.hom f f' := by
  rw [Link.relHom_iff]
  exact ⟨fun h => ⟨h⟩, fun h => h.w⟩

theorem toLink_tens [C.Tensor] (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (e.tens d).toLink = e.toLink.tens d.toLink := rfl

end Obj.Iso

theorem Sq.toLink {e : X ≅ₒ X'} {d : Y ≅ₒ Y'} {f : X ⟶ₒ Y} {f' : X' ⟶ₒ Y'}
    (h : Sq e.hom d.hom f f') :
    e.toLink.relHom d.toLink f f' :=
  (e.toLink_relHom ..).mpr h

namespace AddFun.Link

/-! When a link through the identity functor is obtained by other means,
it is definitionally the link of its iso. -/

theorem iso_toLink (l : (AddFun.id C).Link X Y) : l.iso.toLink = l := rfl

variable {D : Stage} {x y : D.Obj} {F : AddFun C D}

theorem toLink_comp (l : F.Link X x) (e : x ≅ₒ y) : e.toLink.comp l = l.relink e := rfl

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage

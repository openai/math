module
public import OAI.NumberTheory.BSD.Cat.LinkPre
public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Coherence for changing representatives by isomorphisms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj
variable {C D E : Stage} {F : AddFun C D} {K : AddFun D E}
variable {X X' Y Y' : C.Obj} {x x' y y' : D.Obj}
variable {a a' : E.Obj}
variable {l : F.Link X x} {m : F.Link Y y}

section

variable {f : X ⟶ₒ Y} {g : x ⟶ₒ y}

theorem relHom.pre (h : l.relHom m f g)
    (e : X' ≅ₒ X) (e' : Y' ≅ₒ Y) {f' : X' ⟶ₒ Y'}
    (comm : e'.hom ∘ₒ f' = f ∘ₒ e.hom) :
    (l.pre e).relHom (m.pre e') f' g := by
  rw [relHom, pre_map, ← Hom.assoc, comm]
  simp [Hom.assoc]
  exact h

theorem relHom.relink (h : l.relHom m f g)
    (e : x ≅ₒ x') (e' : y ≅ₒ y') {g' : x' ⟶ₒ y'}
    (comm : e'.hom ∘ₒ g = g' ∘ₒ e.hom) :
    (l.relink e).relHom (m.relink e') f g' := by
  rw [relHom, relink_map, h.eq, ← Hom.assoc, comm]
  simp [Hom.assoc]

theorem relCut.pre {U u} (h : l.relCut U u) (e : X' ≅ₒ X) {U'}
    (comm : e.hom.map U' = U) : (l.pre e).relCut U' u := by
  rwa [relCut, pre_cut, comm]

theorem relCut.relink {U u} (h : l.relCut U u) (e : x ≅ₒ x') :
    (l.relink e).relCut U (e.hom.map u) := by
  rw [relCut, relink_cut, h.eq]

theorem relIso.pre {f : X ≅ₒ Y} {g : x ≅ₒ y} (h : l.relIso m f g)
    (e : X' ≅ₒ X) (e' : Y' ≅ₒ Y) {f' : X' ≅ₒ Y'}
    (comm : f'.trans e' = e.trans f) :
    (l.pre e).relIso (m.pre e') f' g :=
  h.hom.pre e e' (congrArg Iso.hom comm)

theorem relIso.relink {f : X ≅ₒ Y} {g : x ≅ₒ y} (h : l.relIso m f g)
    (e : x ≅ₒ x') (e' : y ≅ₒ y') {g' : x' ≅ₒ y'}
    (comm : g.trans e' = e.trans g') :
    (l.relink e).relIso (m.relink e') f g' :=
  h.hom.relink e e' (congrArg Iso.hom comm)

end

theorem comp_pre (k : K.Link x a) (l : F.Link X x) (e : X' ≅ₒ X) :
    k.comp (l.pre e) = (k.comp l).pre e :=
  ((pre_eq ..).mpr ((l.rel_pre e).trans_link k.rel_refl)).symm

theorem relink_comp (k : K.Link x a) (l : F.Link X x) (e : a ≅ₒ a') :
    (k.relink e).comp l = (k.comp l).relink e := rfl

theorem comp_relink (k : K.Link x' a) (l : F.Link X x) (e : x ≅ₒ x') :
    k.comp (l.relink e) = (k.pre e).comp l :=
  (eq_of_rel_id ((l.rel_relink e).trans_link (k.rel_pre e)).hom).symm

variable (l m) [C.Tensor] [D.Tensor] [F.Monoidal]

theorem pre_tens (e : X' ≅ₒ X) (e' : Y' ≅ₒ Y) :
    (l.pre e).tens (m.pre e') = (l.tens m).pre (e.tens e') := by
  symm
  apply (pre_eq ..).mpr
  simpa only [Iso.refl_tens_refl] using (l.rel_pre e).tens (m.rel_pre e')

theorem relink_tens (e : x ≅ₒ x') (e' : y ≅ₒ y') :
    (l.relink e).tens (m.relink e') = (l.tens m).relink (e.tens e') := by
  apply (eq_relink ..).mpr
  simpa only [Iso.refl_tens_refl] using (l.rel_relink e).tens (m.rel_relink e')

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

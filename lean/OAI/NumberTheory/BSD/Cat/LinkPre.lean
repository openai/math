module

public import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Changing the source or target representative by isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open Obj
variable {C D : Stage} {F : AddFun C D}
variable {X X' X'' Y Y' : C.Obj} {x x' x'' y y' : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y)

/-- Pre-compose with a source isomorphism. -/
def pre (e : X' ≅ₒ X) : F.Link X' x :=
  ⟨(F.mapIso e).trans l.iso⟩

theorem rel_pre (e : X' ≅ₒ X) :
    (l.pre e).relIso l e (.refl _) :=
  (relHom_iff ..).mpr rfl

theorem rel_relink (e : x ≅ₒ x') :
    l.relIso (l.relink e) (.refl _) e := by
  simpa only [change_relink] using l.rel_change (l.relink e)

@[simp] theorem pre_refl : l.pre (.refl _) = l := by
  simp [pre]

@[simp] theorem relink_refl : l.relink (.refl _) = l := rfl

theorem pre_pre (e : X' ≅ₒ X) (e' : X'' ≅ₒ X') :
    (l.pre e).pre e' = l.pre (e'.trans e) := by
  simp [pre, Iso.trans_assoc]

theorem relink_relink (e : x ≅ₒ x') (e' : x' ≅ₒ x'') :
    (l.relink e).relink e' = l.relink (e.trans e') := rfl

theorem relink_pre (e : x ≅ₒ x') (f : X' ≅ₒ X) :
    (l.relink e).pre f = (l.pre f).relink e := rfl

theorem pre_cut (e : X' ≅ₒ X) (U : X'.Cut) :
    (l.pre e).cut U = l.cut (e.hom.map U) := by
  rw [l.cut_map_of_injective (l.pre e) e.bijective.1]
  rw [(l.rel_pre e).hom.eq]
  simp

theorem relink_cut (e : x ≅ₒ x') (U : X.Cut) :
    (l.relink e).cut U = e.hom.map (l.cut U) :=
  Hom.comp_map _ _ _

theorem pre_map (e : X' ≅ₒ X) (e' : Y' ≅ₒ Y) (f : X' ⟶ₒ Y') :
    (l.pre e).map (m.pre e') f = l.map m (e'.hom ∘ₒ f ∘ₒ e.symm.hom) := by
  rw [map_comp l (m.pre e') m, map_comp l (l.pre e), (m.rel_pre e').hom.eq,
    (l.rel_pre e).symm.hom.eq]
  simp

theorem relink_map (e : x ≅ₒ x') (e' : y ≅ₒ y') (f : X ⟶ₒ Y) :
    (l.relink e).map (m.relink e') f = e'.hom ∘ₒ l.map m f ∘ₒ e.symm.hom := by
  rw [← (m.rel_relink e').hom.eq, ← (l.rel_relink e).symm.hom.eq,
    ← map_comp, ← map_comp]
  simp

theorem pre_eq_relink (e : X ≅ₒ Y) (f : x ≅ₒ y) :
    m.pre e = l.relink f ↔ l.relIso m e f := by
  rw [relIso, relHom_iff]
  exact ⟨fun h => congrArg (fun k => k.iso.hom) h,
    fun h => Link.ext (Iso.ext_hom h)⟩

theorem pre_eq (n : F.Link Y x) (e : Y ≅ₒ X) :
    l.pre e = n ↔ n.relIso l e (.refl x) :=
  pre_eq_relink n l e (.refl _)

theorem eq_relink (n : F.Link X x') (f : x ≅ₒ x') :
    n = l.relink f ↔ l.relIso n (.refl X) f := by
  rw [← pre_eq_relink, pre_refl]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

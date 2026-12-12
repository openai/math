import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import OAI.CategoryTheory.DGCat.FixedObjects

/-!
Elements in a filtered colimit of modules admit representatives at individual stages.
-/

namespace OAI.CategoryTheory.ModuleCat

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
noncomputable section

variable {J : Type} [SmallCategory J] [IsFiltered J]
variable (X Y : J ⥤ _root_.ModuleCat.{0} ℂ)
namespace FilteredColimit
open ConcreteCategory
local notation "∫" X => colimit X
abbrev inclusion (i : J) : X.obj i →ₗ[ℂ] (colimit X : ModuleCat ℂ) := (colimit.ι X i).hom

abbrev transition {i j : J} (f : i ⟶ j) : X.obj i →ₗ[ℂ] X.obj j := (X.map f).hom

omit [IsFiltered J] in
@[simp] lemma transition_inclusion {i j : J} (f : i⟶j) (x) :
    inclusion X j (transition X f x) = inclusion X i x :=
  congr_hom (colimit.w X f) x

lemma exists_representative (x : (Limits.colimit (C := ModuleCat ℂ) X : ModuleCat ℂ)) :
    ∃ i u, inclusion X i u = x :=
  Concrete.isColimit_exists_rep X (colimit.isColimit X) x

lemma inclusion_eq_iff {i : J} (x y : X.obj i) :
    inclusion X i x = inclusion X i y ↔ ∃ (j : J) (f : i ⟶ j), transition X f x =
      transition X f y :=
  IsColimit.eq_iff' (colimit.isColimit X) x y

open IsFiltered renaming max→max'

lemma exists_common_stage (x : (Limits.colimit (C := ModuleCat ℂ) X : ModuleCat ℂ))
    (y : colimit (C := ModuleCat ℂ) Y) :
    ∃ i u v, inclusion X i u = x ∧ inclusion Y i v = y := by
  obtain ⟨i, x, rfl⟩ := exists_representative X x; obtain ⟨j, y, rfl⟩ := exists_representative Y y; exact ⟨max' i j, _, _, transition_inclusion X (IsFiltered.leftToMax ..) x, transition_inclusion Y (IsFiltered.rightToMax ..) y⟩

omit [IsFiltered J] in
private lemma transition_comp {i j k : J} (f : i⟶j) (g : j⟶k) x :
    transition X g (transition X f x) = transition X (f≫g) x := by
  change (X.map f≫X.map g) x = _; rw [← X.map_comp]

variable {P : Type} [AddCommGroup P] [Module ℂ P]

def cocone (f : ∀ i, X.obj i →ₗ[ℂ] P) (h : ∀ (i j : J) (ν : i⟶j) x, f j (transition X ν x) =
      f i x) :
    Cocone X where
 pt := ModuleCat.of ℂ P
 ι := { app := fun i => ModuleCat.ofHom (f i)
        naturality := by intro i j g; ext x; exact h i j g x }

abbrev desc (f : ∀ i, X.obj i →ₗ[ℂ] P) (h : ∀ (i j : J) (ν : i⟶j) x, f j (transition X ν x) =
      f i x) :
    (colimit X : ModuleCat ℂ) →ₗ[ℂ] P :=
  (colimit.desc X (cocone X f h)).hom

omit [IsFiltered J] in
lemma desc_inclusion (f : ∀ i, X.obj i →ₗ[ℂ] P) h i x : desc X f h (inclusion X i x) = f i x :=
  congr_hom (colimit.ι_desc (cocone X f h) i) _

variable (β : ∀ j, X.obj j →ₗ[ℂ] Y.obj j →ₗ[ℂ] P) (h : ∀ i j (ν : i⟶j) x y,
    β j (transition X ν x) (transition Y ν y) = β i x y)

include h in
private lemma bilinear_compatible {i j : J} (x : X.obj i) (y : Y.obj i) (z : X.obj j) (w : Y.obj j)
 (g : inclusion X i x = inclusion X j z)(r : inclusion Y i y = inclusion Y j w) : β i x y =
   β j z w := by

 let k := max' i j
 let u := IsFiltered.leftToMax i j; let v := IsFiltered.rightToMax i j
 obtain ⟨l, φ, e⟩ :=
   (inclusion_eq_iff X (i := k) ..).mp (show inclusion X k (transition X u x) =
       inclusion X k (transition X v z) from by simpa [k] using g)
 rw [transition_comp, transition_comp] at e
 obtain ⟨m, γ, γh⟩ :=
   (inclusion_eq_iff Y (transition Y ((u≫φ) : i⟶l) y) (transition Y ((v≫φ) : j⟶l) w)).mp
     (by simpa using r)
 calc
  _= β m (transition X γ (transition X (u≫φ) x)) (transition Y γ (transition Y (u≫φ) y)) := by rw [h,h]
  _= β m (transition X γ (transition X (v≫φ) z)) (transition Y γ (transition Y (v≫φ) w)) := by rw [e,γh]
  _=_:= by rw [h,h]

private def descFun (x : (Limits.colimit (C := ModuleCat ℂ) X : ModuleCat ℂ))
    (y : colimit (C := ModuleCat ℂ) Y) :
    P :=
 let o := (exists_common_stage X Y x y).choose
 let u := (exists_common_stage X Y x y).choose_spec.choose
 let v := (exists_common_stage X Y x y).choose_spec.choose_spec.choose
 β o u v

include h in
private lemma descFun_inclusion i (x : X.obj i) (y : Y.obj i) :
    descFun X Y β (inclusion X i x) (inclusion Y i y) = β i x y :=
   bilinear_compatible X Y β h _ _ _ _
     ((exists_common_stage X Y ..).choose_spec.choose_spec.choose_spec.1)
     ((exists_common_stage X Y ..).choose_spec.choose_spec.choose_spec.2)

lemma exists_common_stage_three (Z : J ⥤ ModuleCat.{0} ℂ) (x : (∫ X : ModuleCat ℂ))
    (y : (∫ Y : ModuleCat ℂ)) (z : (∫ Z : ModuleCat ℂ)) :
    ∃ i u v w, inclusion X i u = x ∧ inclusion Y i v = y ∧ inclusion Z i w = z := by
 obtain ⟨i, x, y, rfl, rfl⟩ := exists_common_stage X Y x y; obtain ⟨j, z, rfl⟩ := exists_representative Z z
 exact ⟨max' i j, _, _, _, transition_inclusion X (IsFiltered.leftToMax ..) x,
     transition_inclusion Y (IsFiltered.leftToMax ..) y, transition_inclusion Z
     (IsFiltered.rightToMax ..) z⟩

private lemma exists_common_stage_add (x₁ : (Limits.colimit (C := ModuleCat ℂ) X : ModuleCat ℂ))
    (x₂ : (Limits.colimit (C := ModuleCat ℂ) X : ModuleCat ℂ)) (y : colimit (C := ModuleCat ℂ) Y) :
    ∃ i a b c, inclusion X i a = x₁ ∧ inclusion X i b = x₂ ∧ inclusion Y i c = y := by
 obtain ⟨i, x, z, rfl, rfl⟩ := exists_common_stage X Y x₁ y; obtain ⟨j, y, rfl⟩ := exists_representative X x₂
 exact ⟨max' i j, _, _, _, transition_inclusion X (IsFiltered.leftToMax ..) x,
     transition_inclusion X (IsFiltered.rightToMax ..) y, transition_inclusion Y
     (IsFiltered.leftToMax ..) z⟩

include h in
def bilinearDesc :
    (colimit (C := ModuleCat ℂ) X) →ₗ[ℂ] (colimit (C := _root_.ModuleCat ℂ) Y) →ₗ[ℂ] P where
 toFun a := {
  toFun := fun b => descFun X Y β a b
  map_add':= fun x y=> by obtain ⟨i,x,y,z,hx,hy,r⟩:=exists_common_stage_add Y X x y a; rw [← hx,← hy,← r,←map_add,descFun_inclusion X Y β h,descFun_inclusion X Y β h,descFun_inclusion X Y β h,map_add]
  map_smul':= fun r x=> by obtain ⟨i,x,z,hx,hz⟩:=exists_common_stage Y X x a; rw [←hx,←hz,←map_smul,descFun_inclusion X Y β h,descFun_inclusion X Y β h,map_smul]; rfl }
 map_add' x y := by
   ext a; change descFun X Y β (x+y) a = descFun X Y β x a+descFun X Y β y a
   obtain ⟨i, x, y, z, hx, hy, hz⟩ := exists_common_stage_add X Y x y a
   rw [←hx, ←hy, ←hz, ←map_add, descFun_inclusion X Y β h, descFun_inclusion X Y β h,
       descFun_inclusion X Y β h, map_add, LinearMap.add_apply]
 map_smul' r x := by
   ext a; change descFun X Y β _ _ = r • descFun X Y β x a
   obtain ⟨i, x, z, hx, hz⟩ := exists_common_stage X Y x a
   rw [←hx, ←hz, ←map_smul, descFun_inclusion X Y β h, descFun_inclusion X Y β h, map_smul,
       LinearMap.smul_apply]

lemma bilinearDesc_inclusion i x y :
    bilinearDesc X Y β h (inclusion X i x) (inclusion Y i y) = β i x y :=
  descFun_inclusion X Y β h i x y

end FilteredColimit

end

end OAI.CategoryTheory.ModuleCat

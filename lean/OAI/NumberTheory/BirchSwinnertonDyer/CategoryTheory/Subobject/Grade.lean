module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.GradeDefs
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Subquotient calculus
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

section
variable {S T : Subobject X}

lemma kernel_gradeπ (S T : Subobject X) :
    kernelSubobject (gradeπ S T) = S.pull T.arrow := by
  have h := kernel_comp (gradeπ S T) (gradeι S T)
  rw [gradeπ_gradeι, kernel_comp, kernel_proj,
    (kernel_eq_bot_iff (f := gradeι S T)).mpr inferInstance, pull_bot] at h
  exact h.symm

lemma image_gradeι (S T : Subobject X) :
    imageSubobject (gradeι S T) = T.push S.proj :=
  image_arrow _

lemma isZero_grade_iff : IsZero (grade S T) ↔ T ≤ S := by
  have : IsZero (grade S T) ↔ gradeι S T = 0 :=
    ⟨fun h ↦ h.eq_of_src _ _, fun h ↦ IsZero.iff_id_eq_zero _ |>.mpr (by
      rw [← cancel_mono (gradeι S T), Category.id_comp, zero_comp, h])⟩
  rw [this, ← image_eq_bot_iff, image_gradeι, push_eq_bot_iff, kernel_proj]

@[reassoc (attr := simp)]
lemma ofLE_gradeπ (h : S ≤ T) : ofLE S T h ≫ gradeπ S T = 0 := by
  rw [← cancel_mono (gradeι S T), Category.assoc, gradeπ_gradeι, ofLE_arrow_assoc,
    cokernel.condition, zero_comp]

lemma image_ofLE (h : S ≤ T) : imageSubobject (ofLE S T h) = S.pull T.arrow := by
  apply push_injective T.arrow
  rw [← image_comp, ofLE_arrow, image_arrow, push_pull, image_arrow, inf_eq_right.mpr h]

@[simps, reducible]
def gradeSC (h : S ≤ T) : ShortComplex C :=
  ShortComplex.mk _ _ (ofLE_gradeπ h)

lemma gradeSC_shortExact (h : S ≤ T) : (gradeSC h).ShortExact where
  exact := by rw [ShortComplex.exact_iff_image_eq_kernel, gradeSC_f, gradeSC_g, image_ofLE, kernel_gradeπ]
  mono_f := inferInstanceAs (Mono (ofLE S T h))
  epi_g := inferInstanceAs (Epi (gradeπ S T))

@[reassoc (attr := simp)]
lemma gradeι_quotOfLE (h : S ≤ T) : gradeι S T ≫ quotOfLE h = 0 := by
  rw [← cancel_epi (gradeπ S T), gradeπ_gradeι_assoc, proj_quotOfLE,
    cokernel.condition, comp_zero]

lemma kernel_quotOfLE (h : S ≤ T) : kernelSubobject (quotOfLE h) = T.push S.proj := by
  apply pull_injective S.proj
  rw [← kernel_comp, proj_quotOfLE, kernel_proj, pull_push, kernel_proj, sup_eq_right.mpr h]

@[simps, reducible]
def gradeSC' (h : S ≤ T) : ShortComplex C :=
  ShortComplex.mk _ _ (gradeι_quotOfLE h)

lemma gradeSC'_shortExact (h : S ≤ T) : (gradeSC' h).ShortExact where
  exact := by rw [ShortComplex.exact_iff_image_eq_kernel, gradeSC'_f, gradeSC'_g, image_gradeι, kernel_quotOfLE]
  mono_f := inferInstanceAs (Mono (gradeι S T))
  epi_g := inferInstanceAs (Epi (quotOfLE h))

instance gradeπ_bot_isIso (T : Subobject X) : IsIso (gradeπ ⊥ T) := by
  rw [isIso_iff_mono_and_epi, ← kernel_eq_bot_iff, kernel_gradeπ, pull_bot]
  exact ⟨kernel_eq_bot_iff.mpr inferInstance, inferInstance⟩

instance gradeι_top_isIso (S : Subobject X) : IsIso (gradeι S ⊤) := by
  rw [isIso_iff_mono_and_epi, ← image_eq_top_iff, image_gradeι, push_top]
  exact ⟨inferInstance, image_eq_top_iff.mpr inferInstance⟩

end

section Map

variable {S T : Subobject X} {S' T' : Subobject Y} {S'' T'' : Subobject Z}

lemma push_quotMap (f : X ⟶ Y) (h : S.push f ≤ S') (T : Subobject X) :
    (T.push S.proj).push (quotMap f h) = (T.push f).push S'.proj := by
  rw [← push_comp, proj_quotMap, push_comp]

def gradeMap (f : X ⟶ Y) (h : S.push f ≤ S') (k : T.push f ≤ T') :
    grade S T ⟶ grade S' T' :=
  subRestrict (S := T.push S.proj) (T := T'.push S'.proj) (quotMap f h)
    (by rw [push_quotMap]; exact push_mono _ k)

variable (f : X ⟶ Y) (h : S.push f ≤ S') (k : T.push f ≤ T')

@[reassoc (attr := simp)]
lemma gradeMap_gradeι : gradeMap f h k ≫ gradeι S' T' = gradeι S T ≫ quotMap f h :=
  subRestrict_arrow ..

@[reassoc (attr := simp)]
lemma gradeπ_gradeMap : gradeπ S T ≫ gradeMap f h k = subRestrict f k ≫ gradeπ S' T' := by
  rw [← cancel_mono (gradeι S' T'), Category.assoc, gradeMap_gradeι, gradeπ_gradeι_assoc,
    proj_quotMap, Category.assoc, gradeπ_gradeι, subRestrict_arrow_assoc]

@[simp]
lemma gradeMap_id (S T : Subobject X) :
    gradeMap (𝟙 X) (push_id_le (le_refl S)) (push_id_le (le_refl T)) = 𝟙 _ := by
  rw [← cancel_mono (gradeι S T), gradeMap_gradeι, quotMap_id,
    Category.comp_id, Category.id_comp]

lemma gradeMap_comp (g : Y ⟶ Z) (h' : S'.push g ≤ S'') (k' : T'.push g ≤ T'') :
    gradeMap (f ≫ g) (push_comp_le h h') (push_comp_le k k') =
      gradeMap f h k ≫ gradeMap g h' k' := by
  rw [← cancel_mono (gradeι S'' T''), gradeMap_gradeι, quotMap_comp f g h h',
    Category.assoc, gradeMap_gradeι, gradeMap_gradeι_assoc]

lemma gradeMap_add (g : X ⟶ Y) (h' : S.push g ≤ S') (k' : T.push g ≤ T') :
    gradeMap (f+g) (push_add_le_same h h') (push_add_le_same k k') =
      gradeMap f h k + gradeMap g h' k' := by
  rw [← cancel_mono (gradeι S' T'), gradeMap_gradeι, quotMap_add f g h h',
    Preadditive.add_comp, gradeMap_gradeι, gradeMap_gradeι, Preadditive.comp_add]

lemma gradeMap_eq_zero_iff : gradeMap f h k = 0 ↔ T.push f ≤ S' := by
  rw [← cancel_mono (gradeι S' T'), ← cancel_epi (gradeπ S T),
    gradeMap_gradeι, gradeπ_gradeι_assoc, proj_quotMap, zero_comp, comp_zero, push_le_iff]

lemma image_gradeMap_push :
    (imageSubobject (gradeMap f h k)).push (gradeι S' T') = (T.push f).push S'.proj := by
  rw [← image_comp, gradeMap_gradeι, image_comp, image_gradeι, push_quotMap]

lemma kernel_gradeMap_pull :
    (kernelSubobject (gradeMap f h k)).pull (gradeπ S T) = (S'.pull f).pull T.arrow := by
  rw [← kernel_comp, gradeπ_gradeMap, kernel_comp, kernel_gradeπ,
    ← pull_comp, subRestrict_arrow, pull_comp]

lemma epi_gradeMap_iff :
    Epi (gradeMap f h k) ↔ T' ≤ S' ⊔ T.push f := by
  rw [← image_eq_top_iff, ← top_le_iff, ← push_le_push_iff (gradeι S' T'),
    push_top, image_gradeMap_push, image_gradeι, push_le_iff_le_pull,
    pull_push, kernel_proj]

lemma mono_gradeMap_iff :
    Mono (gradeMap f h k) ↔ T ⊓ S'.pull f ≤ S := by
  rw [← kernel_eq_bot_iff, ← le_bot_iff, ← pull_le_pull_iff (gradeπ S T),
    pull_bot, kernel_gradeMap_pull, kernel_gradeπ, ← push_le_iff_le_pull,
    push_pull, image_arrow]

end Map

section OfLE
variable {S T S' T' : Subobject X}

def gradeOfLE (h : S ≤ S') (k : T ≤ T') : grade S T ⟶ grade S' T' :=
  gradeMap (𝟙 X) (push_id_le h) (push_id_le k)

variable (h : S ≤ S') (k : T ≤ T')

@[reassoc (attr := simp)]
lemma gradeOfLE_gradeι :
    gradeOfLE h k ≫ gradeι S' T' = gradeι S T ≫ quotOfLE h :=
  gradeMap_gradeι ..

@[reassoc (attr := simp)]
lemma gradeπ_gradeOfLE :
    gradeπ S T ≫ gradeOfLE h k = ofLE T T' k ≫ gradeπ S' T' := by
  rw [gradeOfLE, gradeπ_gradeMap, subRestrict_ofLE]

lemma mono_gradeOfLE_iff : Mono (gradeOfLE h k) ↔ T ⊓ S' ≤ S := by
  rw [gradeOfLE, mono_gradeMap_iff, pull_id]

lemma epi_gradeOfLE_iff : Epi (gradeOfLE h k) ↔ T' ≤ S' ⊔ T := by
  rw [gradeOfLE, epi_gradeMap_iff, push_id]

lemma gradeOfLE_eq_zero_iff : gradeOfLE h k = 0 ↔ T ≤ S' := by
  rw [gradeOfLE, gradeMap_eq_zero_iff, push_id]

@[simp]
lemma gradeOfLE_refl (S T : Subobject X) :
    gradeOfLE (le_refl S) (le_refl T) = 𝟙 _ :=
  gradeMap_id S T

@[reassoc (attr := simp)]
lemma gradeOfLE_comp {S'' T'' : Subobject X} (h' : S' ≤ S'') (k' : T' ≤ T'') :
    gradeOfLE h k ≫ gradeOfLE h' k' = gradeOfLE (h.trans h') (k.trans k') := by
  rw [gradeOfLE, gradeOfLE, ← gradeMap_comp]
  simp only [Category.id_comp]
  rfl

instance (S : Subobject X) (k : T ≤ T') : Mono (gradeOfLE (le_refl S) k) :=
  (mono_gradeOfLE_iff ..).mpr _root_.inf_le_right

instance (h : S ≤ S') (T : Subobject X) : Epi (gradeOfLE h (le_refl T)) :=
  (epi_gradeOfLE_iff ..).mpr le_sup_right

/-- The short exact sequence `T/S ⟶ U/S ⟶ U/T`. -/
@[simps, reducible]
def gradeSC₃ {S T U : Subobject X} (h : S ≤ T) (k : T ≤ U) : ShortComplex C :=
  ShortComplex.mk (gradeOfLE (le_refl S) k) (gradeOfLE h (le_refl U)) (by
    rw [gradeOfLE_comp, gradeOfLE_eq_zero_iff])

lemma kernel_gradeOfLE :
    kernelSubobject (gradeOfLE h k) = (S'.push S.proj).pull (gradeι S T) := by
  rw [← kernel_quotOfLE h, ← kernel_comp, ← gradeOfLE_gradeι h k, kernel_comp,
    (kernel_eq_bot_iff (f := gradeι S' T')).mpr inferInstance, pull_bot]

lemma image_gradeOfLE_push :
    (imageSubobject (gradeOfLE h k)).push (gradeι S' T') = T.push S'.proj := by
  rw [gradeOfLE, image_gradeMap_push, push_id]

lemma gradeSC₃_shortExact {S T U : Subobject X} (h : S ≤ T) (k : T ≤ U) :
    (gradeSC₃ h k).ShortExact where
  exact := by
    rw [ShortComplex.exact_iff_image_eq_kernel, gradeSC₃_f, gradeSC₃_g]
    apply push_injective (gradeι S U)
    rw [image_gradeOfLE_push, kernel_gradeOfLE, push_pull_of_le]
    rw [image_gradeι]
    exact push_mono _ k
  mono_f := inferInstanceAs (Mono (gradeOfLE (le_refl S) k))
  epi_g := inferInstanceAs (Epi (gradeOfLE h (le_refl U)))

end OfLE

instance (S T : Subobject X) : IsIso (gradeOfLE (show S ⊓ T ≤ S from _root_.inf_le_left) (le_refl T)) := by
  rw [isIso_iff_mono_and_epi, mono_gradeOfLE_iff]
  exact ⟨(inf_comm ..).le, inferInstance⟩

instance (S T : Subobject X) : IsIso (gradeOfLE (le_refl S) (show T ≤ S ⊔ T from le_sup_right)) := by
  rw [isIso_iff_mono_and_epi, epi_gradeOfLE_iff]
  exact ⟨inferInstance, le_rfl⟩

def gradeInfIso (S T : Subobject X) : grade (S ⊓ T) T ≅ grade S T :=
  asIso (gradeOfLE _root_.inf_le_left (le_refl T))

def gradeSupIso (S T : Subobject X) : grade S T ≅ grade S (S ⊔ T) :=
  asIso (gradeOfLE (le_refl S) le_sup_right)

section Interval
variable (S T : Subobject X)

/-- Promote a subobject of a grade to a subobject of the ambient object. -/
def ofGrade (U : Subobject (grade S T)) : Subobject X :=
  (U.push (gradeι S T)).pull S.proj

def toGrade (U : Subobject X) : Subobject (grade S T) :=
  (U.push S.proj).pull (gradeι S T)

lemma le_ofGrade (U : Subobject (grade S T)) : S ≤ ofGrade S T U :=
  (kernel_proj S).ge.trans (kernel_le_pull ..)

lemma ofGrade_top : ofGrade S T ⊤ = S ⊔ T := by
  rw [ofGrade, push_top, image_gradeι, pull_push, kernel_proj]

lemma ofGrade_le_ofGrade_iff {U V : Subobject (grade S T)} :
    ofGrade S T U ≤ ofGrade S T V ↔ U ≤ V := by
  rw [ofGrade, ofGrade, pull_le_pull_iff, push_le_push_iff]

@[simp]
lemma toGrade_ofGrade (U : Subobject (grade S T)) :
    toGrade S T (ofGrade S T U) = U := by
  rw [toGrade, ofGrade, push_pull_of_epi, pull_push_of_mono]

lemma ofGrade_toGrade (U : Subobject X) :
    ofGrade S T (toGrade S T U) = (S ⊔ T) ⊓ (S ⊔ U) := by
  rw [toGrade, ofGrade, push_pull, image_gradeι, pull_inf, pull_push, pull_push, kernel_proj]

variable {S T} in
def gradeInterval (h : S ≤ T) : Subobject (grade S T) ≃o Set.Icc S T where
  toFun U := ⟨ofGrade S T U, le_ofGrade .., by
    exact ((ofGrade_le_ofGrade_iff ..).mpr le_top).trans_eq
      ((ofGrade_top ..).trans (sup_eq_right.mpr h))⟩
  invFun U := toGrade S T U.1
  left_inv U := toGrade_ofGrade ..
  right_inv U := Subtype.ext (show ofGrade S T (toGrade S T U.1) = U.1 from by
    rw [ofGrade_toGrade, sup_eq_right.mpr h, sup_eq_right.mpr U.2.1, inf_eq_right.mpr U.2.2])
  map_rel_iff' := ofGrade_le_ofGrade_iff S T

end Interval

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

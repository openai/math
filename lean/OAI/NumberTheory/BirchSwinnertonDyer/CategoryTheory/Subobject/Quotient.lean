module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Restriction and quotient maps
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits


variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- The canonical short exact sequence for a subobject. -/
@[simps, reducible]
def subSC (S : Subobject X) : ShortComplex C :=
  ShortComplex.mk _ _ (cokernel.condition S.arrow)

lemma subSC_shortExact (S : Subobject X) : S.subSC.ShortExact where
  exact := ShortComplex.cokernelSequence_exact S.arrow
  mono_f := inferInstanceAs (Mono S.arrow)
  epi_g := inferInstanceAs (Epi S.proj)

lemma image_arrow (S : Subobject X) : imageSubobject S.arrow = S := by
  rw [← push_top, push_arrow_top]

lemma kernel_proj (S : Subobject X) : kernelSubobject S.proj = S := by
  rw [← pull_bot, pull_proj_bot]

lemma push_self_proj (S : Subobject X) : S.push S.proj = ⊥ := by
  rw [push_eq_bot_iff, kernel_proj]

lemma pull_self_arrow (S : Subobject X) : S.pull S.arrow = ⊤ := by
  rw [pull_eq_top_iff, image_arrow]

def subInterval (S : Subobject X) :
    Subobject (S : C) ≃o Set.Iic S where
  toFun T := ⟨T.push S.arrow, (push_le_image _ _).trans_eq (image_arrow S)⟩
  invFun T := T.1.pull S.arrow
  left_inv T := pull_push_of_mono _ _
  right_inv T := Subtype.ext (push_pull_of_le (by rw [image_arrow]; exact T.2))
  map_rel_iff' := push_le_push_iff _

def quotInterval (S : Subobject X) :
    Subobject S.quot ≃o Set.Ici S where
  toFun T := ⟨T.pull S.proj, (kernel_proj S).ge.trans (kernel_le_pull S.proj T)⟩
  invFun T := T.1.push S.proj
  left_inv T := push_pull_of_epi _ _
  right_inv T := Subtype.ext (pull_push_of_le (by rw [kernel_proj]; exact T.2))
  map_rel_iff' := pull_le_pull_iff _

lemma le_iff_arrow_proj {S T : Subobject X} : S ≤ T ↔ S.arrow ≫ T.proj = 0 := by
  rw [← le_kernel_iff, kernel_proj]

variable {S : Subobject X} {T : Subobject Y} {U : Subobject Z}

def subRestrict (f : X ⟶ Y) (h : S.push f ≤ T) : (S : C) ⟶ (T : C) :=
  T.factorThru (S.arrow ≫ f) (image_le_iff.mp h)

@[reassoc (attr := simp)]
lemma subRestrict_arrow (f : X ⟶ Y) (h : S.push f ≤ T) :
    subRestrict f h ≫ T.arrow = S.arrow ≫ f :=
  T.factorThru_arrow ..

def quotMap (f : X ⟶ Y) (h : S.push f ≤ T) : S.quot ⟶ T.quot :=
  cokernel.desc _ (f ≫ T.proj) (push_le_iff.mp h)

@[reassoc (attr := simp)]
lemma proj_quotMap (f : X ⟶ Y) (h : S.push f ≤ T) :
    S.proj ≫ quotMap f h = f ≫ T.proj :=
  cokernel.π_desc ..

lemma push_comp_le {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : S.push f ≤ T) (k : T.push g ≤ U) :
    S.push (f ≫ g) ≤ U := by
  rw [push_comp]
  exact (push_mono g h).trans k

lemma push_id_le {S S' : Subobject X} (h : S ≤ S') : S.push (𝟙 X) ≤ S' := by
  rwa [push_id]

lemma subRestrict_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : S.push f ≤ T) (k : T.push g ≤ U) :
    subRestrict (f ≫ g) (push_comp_le h k) = subRestrict f h ≫ subRestrict g k := by
  rw [← cancel_mono U.arrow, Category.assoc, subRestrict_arrow, subRestrict_arrow,
    subRestrict_arrow_assoc]

lemma quotMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : S.push f ≤ T) (k : T.push g ≤ U) :
    quotMap (f ≫ g) (push_comp_le h k) = quotMap f h ≫ quotMap g k := by
  rw [← cancel_epi S.proj, proj_quotMap, proj_quotMap_assoc, Category.assoc, proj_quotMap]

@[simp]
lemma subRestrict_id (S : Subobject X) :
    subRestrict (𝟙 X) (push_id_le (le_refl S)) = 𝟙 _ := by
  rw [← cancel_mono S.arrow]; simp

@[simp]
lemma quotMap_id (S : Subobject X) :
    quotMap (𝟙 X) (push_id_le (le_refl S)) = 𝟙 _ := by
  rw [← cancel_epi S.proj, proj_quotMap, Category.id_comp, Category.comp_id]

def quotOfLE {S T : Subobject X} (h : S ≤ T) : S.quot ⟶ T.quot :=
  quotMap (𝟙 X) (push_id_le h)

@[reassoc (attr := simp)]
lemma proj_quotOfLE {S T : Subobject X} (h : S ≤ T) : S.proj ≫ quotOfLE h = T.proj := by
  rw [quotOfLE, proj_quotMap, Category.id_comp]

lemma subRestrict_ofLE {S T : Subobject X} (h : S ≤ T) :
    subRestrict (𝟙 X) (push_id_le h) = ofLE S T h := by
  rw [← cancel_mono T.arrow]; simp

lemma push_add_le_same {f g : X ⟶ Y} (hf : S.push f ≤ T) (hg : S.push g ≤ T) :
    S.push (f + g) ≤ T :=
  (push_add_le ..).trans (sup_le hf hg)

lemma subRestrict_add (f g : X ⟶ Y) (hf : S.push f ≤ T) (hg : S.push g ≤ T) :
    subRestrict (f+g) (push_add_le_same hf hg) = subRestrict f hf + subRestrict g hg := by
  rw [← cancel_mono T.arrow]
  simp [Preadditive.add_comp, Preadditive.comp_add]

lemma quotMap_add (f g : X ⟶ Y) (hf : S.push f ≤ T) (hg : S.push g ≤ T) :
    quotMap (f+g) (push_add_le_same hf hg) = quotMap f hf + quotMap g hg := by
  rw [← cancel_epi S.proj, Preadditive.comp_add, proj_quotMap, proj_quotMap, proj_quotMap,
      Preadditive.add_comp]

variable (f : X ⟶ Y) (h : S.push f ≤ T)

lemma image_subRestrict_push :
    (imageSubobject (subRestrict f h)).push T.arrow = S.push f := by
  rw [← image_comp, subRestrict_arrow, push]

lemma kernel_quotMap_pull :
    (kernelSubobject (quotMap f h)).pull S.proj = T.pull f := by
  rw [← kernel_comp, proj_quotMap, kernel_comp, kernel_proj]

lemma kernel_subRestrict :
    kernelSubobject (subRestrict f h) = (kernelSubobject f).pull S.arrow := by
  rw [← kernel_comp, ← subRestrict_arrow f h, kernel_comp,
    (kernel_eq_bot_iff (f := T.arrow)).mpr (by infer_instance), pull_bot]

lemma image_quotMap :
    imageSubobject (quotMap f h) = (imageSubobject f).push T.proj := by
  rw [← image_comp, ← proj_quotMap f h, image_comp,
    (image_eq_top_iff (f := S.proj)).mpr (by infer_instance), push_top]

lemma epi_subRestrict_iff : Epi (subRestrict f h) ↔ S.push f = T := by
  rw [← image_eq_top_iff, ← (push_injective T.arrow).eq_iff,
    image_subRestrict_push, push_arrow_top]

lemma mono_quotMap_iff : Mono (quotMap f h) ↔ T.pull f = S := by
  rw [← kernel_eq_bot_iff, ← (pull_injective S.proj).eq_iff,
    kernel_quotMap_pull, pull_proj_bot]

lemma mono_subRestrict_iff :
    Mono (subRestrict f h) ↔ S ⊓ kernelSubobject f = ⊥ := by
  rw [← kernel_eq_bot_iff, kernel_subRestrict, ← (push_injective S.arrow).eq_iff,
    push_pull, image_arrow, push_bot]

lemma epi_quotMap_iff :
    Epi (quotMap f h) ↔ T ⊔ imageSubobject f = ⊤ := by
  rw [← image_eq_top_iff, image_quotMap, ← (pull_injective T.proj).eq_iff,
    pull_push, kernel_proj, pull_top]

lemma subRestrict_eq_zero_iff : subRestrict f h = 0 ↔ S ≤ kernelSubobject f := by
  rw [← cancel_mono T.arrow, subRestrict_arrow, zero_comp, le_kernel_iff]

lemma quotMap_eq_zero_iff : quotMap f h = 0 ↔ imageSubobject f ≤ T := by
  rw [← image_eq_bot_iff, image_quotMap, push_eq_bot_iff, kernel_proj]

instance [Mono f] : Mono (subRestrict f h) := by
  rw [mono_subRestrict_iff, kernel_eq_bot_iff.mpr inferInstance, inf_bot_eq]

instance [Epi f] : Epi (quotMap f h) := by
  rw [epi_quotMap_iff, image_eq_top_iff.mpr inferInstance, sup_top_eq]

instance {S T : Subobject X} (h : S ≤ T) : Epi (quotOfLE h) := by
  unfold quotOfLE; infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Subobjects and functors of abelian categories

* Any functor gives an action `fmap` (follow by image), monotone, with lax compatibilities.
* On the right-exact side (or additive + preserves epis) these become equalities for
  pushforwards and joins; on the left-exact side, for pullbacks and meets.
-/

@[expose] public section

noncomputable section

universe v u v' u' v'' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits BSD.SharedCat FM

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {X Y : C}

lemma image_comp_epi {Y Z W : D} (e : Y ⟶ Z) [Epi e] (f : Z ⟶ W) :
    imageSubobject (e ≫ f) = imageSubobject f := by
  rw [image_comp, image_eq_top_iff.mpr inferInstance, push_top]

lemma fmap_def (F : C ⥤ D) (S : Subobject X) :
    fmap F S = imageSubobject (F.map S.arrow) := rfl

lemma fmap_mono (F : C ⥤ D) {S T : Subobject X} (h : S ≤ T) :
    fmap F S ≤ fmap F T := by
  rw [fmap_def, fmap_def]
  rw [← ofLE_arrow h, F.map_comp]
  exact imageSubobject_comp_le _ _

lemma fmap_mk (F : C ⥤ D) (i : X ⟶ Y) [Mono i] :
    fmap F (mk i) = imageSubobject (F.map i) := by
  rw [fmap_def, ← underlyingIso_hom_comp_eq_mk, F.map_comp]
  exact image_comp_epi _ _

@[simp] lemma fmap_top (F : C ⥤ D) :
    fmap F (⊤ : Subobject X) = ⊤ := by
  rw [top_eq_id, fmap_mk, F.map_id, image_eq_top_iff]
  infer_instance

lemma push_fmap_le_of_natTrans {F G : C ⥤ D} (η : F ⟶ G) (S : Subobject X) :
    push (η.app X) (fmap F S) ≤ fmap G S := by
  rw [fmap_def, fmap_def, ← image_comp, η.naturality]
  exact imageSubobject_comp_le _ _

lemma push_fmap_of_natTrans {F G : C ⥤ D} (η : F ⟶ G) (S : Subobject X)
    [Epi (η.app (S : C))] : push (η.app X) (fmap F S) = fmap G S := by
  rw [fmap_def, fmap_def, ← image_comp, η.naturality, image_comp_epi]

lemma pull_fmap_of_iso {F G : C ⥤ D} (e : F ≅ G) (S : Subobject X) :
    pull (e.hom.app X) (fmap G S) = fmap F S := by
  rw [← push_fmap_of_natTrans e.hom, pull_push_of_mono]

section Lax

variable [Abelian C]

@[simp] lemma fmap_id (S : Subobject X) : fmap (𝟭 C) S = S := by
  change imageSubobject S.arrow = S
  rw [imageSubobject_mono, mk_arrow]

lemma image_le_fmap (F : C ⥤ D) (f : X ⟶ Y) :
    imageSubobject (F.map f) ≤ fmap F (imageSubobject f) := by
  change _ ≤ fmap F (mk (image.ι f))
  rw [fmap_mk]
  exact (by simpa only [← F.map_comp, image.fac] using
    imageSubobject_comp_le (F.map (factorThruImage f)) (F.map (image.ι f)))

lemma push_fmap_le (F : C ⥤ D) (f : X ⟶ Y) (S : Subobject X) :
    push (F.map f) (fmap F S) ≤ fmap F (push f S) := by
  rw [fmap_def, ← image_comp, ← F.map_comp]
  exact image_le_fmap F _

lemma fmap_pull_le (F : C ⥤ D) (f : X ⟶ Y) (T : Subobject Y) :
    fmap F (pull f T) ≤ pull (F.map f) (fmap F T) :=
  push_le_iff_le_pull.mp
    ((push_fmap_le F f _).trans (fmap_mono F (push_pull_le _ _)))

@[simp] lemma fmap_bot (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    fmap F (⊥ : Subobject X) = ⊥ := by
  rw [Subobject.bot_eq_zero, fmap_mk, F.map_zero, imageSubobject_zero]

end Lax

lemma fmap_comp_le (F : C ⥤ D) (G : D ⥤ E) (S : Subobject X) :
    fmap (F ⋙ G) S ≤ fmap G (fmap F S) :=
  image_le_fmap G (F.map S.arrow)

section Right

variable [Abelian C] (F : C ⥤ D) [F.PreservesEpimorphisms]

lemma fmap_image (f : X ⟶ Y) :
    fmap F (imageSubobject f) = imageSubobject (F.map f) := by
  change fmap F (mk (image.ι f)) = _
  rw [fmap_mk]
  symm
  simpa only [← F.map_comp, image.fac] using
    image_comp_epi (F.map (factorThruImage f)) (F.map (image.ι f))

lemma fmap_push (f : X ⟶ Y) (S : Subobject X) :
    fmap F (push f S) = push (F.map f) (fmap F S) := by
  rw [push, fmap_image, F.map_comp, image_comp, fmap_def]

variable [F.Additive]

/-- Forward image on subobjects preserves joins for right-exact functors.
Only additivity and preservation of epimorphisms are needed. -/
lemma fmap_sup (S T : Subobject X) :
    fmap F (S ⊔ T) = fmap F S ⊔ fmap F T := by
  apply le_antisymm _ (sup_le (fmap_mono F le_sup_left) (fmap_mono F le_sup_right))
  have e : biprod.desc S.arrow T.arrow = biprod.fst ≫ S.arrow + biprod.snd ≫ T.arrow := by
    ext <;> simp
  rw [sup_eq_image_desc, fmap_image, e, F.map_add, F.map_comp, F.map_comp, ← push_top]
  refine (push_add_le _ _ _).trans (sup_le_sup ?_ ?_)
  · rw [push_comp]
    exact push_le_image _ _
  · rw [push_comp]
    exact push_le_image _ _

end Right

lemma fmap_comp (F : C ⥤ D) (G : D ⥤ E) [G.PreservesEpimorphisms]
    (S : Subobject X) : fmap (F ⋙ G) S = fmap G (fmap F S) :=
  (fmap_image G (F.map S.arrow)).symm

section Left

section Mono

variable (F : C ⥤ D) [F.PreservesMonomorphisms]

lemma fmap_eq_mk (S : Subobject X) :
    fmap F S = mk (F.map S.arrow) :=
  imageSubobject_mono _

lemma fmap_comp_of_mono (G : D ⥤ E) (S : Subobject X) :
    fmap (F ⋙ G) S = fmap G (fmap F S) := by
  rw [fmap_eq_mk F, fmap_mk]
  rfl

end Mono

variable [Abelian C] (F : C ⥤ D) [PreservesFiniteLimits F]

lemma fmap_pull (f : X ⟶ Y) (T : Subobject Y) :
    fmap F (pull f T) = pull (F.map f) (fmap F T) := by
  apply le_antisymm (fmap_pull_le _ _ _)
  have pb := (Subobject.isPullback f T).map F
  rw [FM.le_iff]
  simp only [fmap_eq_mk F, mem_pull, mem_mk]
  rintro x ⟨y, h⟩
  obtain ⟨z, _, hz⟩ := pb.ex_el y x h
  exact ⟨z, hz⟩

lemma fmap_kernel (f : X ⟶ Y) :
    fmap F (kernelSubobject f) = kernelSubobject (F.map f) := by
  rw [← pull_bot, fmap_pull, fmap_bot, pull_bot]

lemma fmap_inf (S T : Subobject X) :
    fmap F (S ⊓ T) = fmap F S ⊓ fmap F T := by
  apply le_antisymm (_root_.le_inf (fmap_mono F _root_.inf_le_left)
    (fmap_mono F _root_.inf_le_right))
  have pb := (inf_isPullback S T).map F
  rw [FM.le_iff]
  simp only [fmap_eq_mk F, mem_inf, mem_mk]
  rintro _ ⟨⟨s, rfl⟩, t, h⟩
  obtain ⟨p, rfl, _⟩ := pb.ex_el s t h.symm
  exact ⟨p, by rw [← ap_comp, ← F.map_comp, ofLE_arrow]⟩

end Left

section Faithful

variable [Abelian C] (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Faithful]

lemma fmap_le_fmap_iff (S T : Subobject X) :
    fmap F S ≤ fmap F T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fmap_mono F⟩
  rw [← pull_proj_bot T, pull_bot, le_kernel_iff]
  apply F.map_injective
  rw [F.map_comp, F.map_zero, ← image_le_kernel_iff]
  exact h.trans (image_le_kernel_iff.mpr (by rw [← F.map_comp, cokernel.condition, F.map_zero]))

lemma fmap_injective : Function.Injective (fmap (X := X) F) :=
  fun _ _ h => le_antisymm ((fmap_le_fmap_iff F _ _).mp h.le)
    ((fmap_le_fmap_iff F _ _).mp h.ge)

end Faithful

section Finite

variable [Abelian C]

lemma fmap_finset_sup (F : C ⥤ D) [F.PreservesEpimorphisms] [F.Additive]
    {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    fmap F (s.sup S) = s.sup (fun i => fmap F (S i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, fmap_sup, ih]

lemma fmap_finset_inf (F : C ⥤ D) [PreservesFiniteLimits F]
    {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    fmap F (s.inf S) = s.inf (fun i => fmap F (S i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.inf_insert, fmap_inf, ih]

end Finite

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

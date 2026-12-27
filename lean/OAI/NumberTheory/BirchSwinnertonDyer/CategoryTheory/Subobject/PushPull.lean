module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Image and preimage calculus for abelian categories
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits BSD.SharedCat
open FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

section Adjunction

lemma push_le_iff_le_pull {f : X ⟶ Y} {S : Subobject X} {T : Subobject Y} :
    S.push f ≤ T ↔ S ≤ T.pull f := by
  simp only [FM.le_iff, mem_push, mem_pull]
  constructor
  · exact fun h _ hx => h ⟨_, hx, rfl⟩
  · rintro h _ ⟨_, hx, rfl⟩
    exact h hx

lemma gc_push_pull (f : X ⟶ Y) : GaloisConnection (push f) (pull f) :=
  fun _ _ => push_le_iff_le_pull

lemma push_mono {S T : Subobject X} (f : X ⟶ Y) (h : S ≤ T) :
    S.push f ≤ T.push f :=
  (gc_push_pull f).monotone_l h

lemma pull_mono {S T : Subobject Y} (f : X ⟶ Y) (h : S ≤ T) :
    S.pull f ≤ T.pull f :=
  (gc_push_pull f).monotone_u h

lemma le_pull_push (f : X ⟶ Y) (S : Subobject X) : S ≤ (S.push f).pull f :=
  push_le_iff_le_pull.mp le_rfl

lemma push_pull_le (f : X ⟶ Y) (T : Subobject Y) : (T.pull f).push f ≤ T :=
  push_le_iff_le_pull.mpr le_rfl

@[simp] lemma push_bot (f : X ⟶ Y) : push f ⊥ = ⊥ :=
  (gc_push_pull f).l_bot

@[simp] lemma pull_top (f : X ⟶ Y) : pull f ⊤ = ⊤ :=
  (gc_push_pull f).u_top

lemma push_sup (f : X ⟶ Y) (S T : Subobject X) :
    push f (S ⊔ T) = push f S ⊔ push f T :=
  (gc_push_pull f).l_sup

lemma pull_inf (f : X ⟶ Y) (S T : Subobject Y) :
    pull f (S ⊓ T) = pull f S ⊓ pull f T :=
  (gc_push_pull f).u_inf

lemma push_iSup [SubobjectComplete C] {ι : Sort*} (f : X ⟶ Y)
    (S : ι → Subobject X) : push f (⨆ i, S i) = ⨆ i, push f (S i) :=
  (gc_push_pull f).l_iSup

lemma pull_iInf [SubobjectComplete C] {ι : Sort*} (f : X ⟶ Y)
    (S : ι → Subobject Y) : pull f (⨅ i, S i) = ⨅ i, pull f (S i) :=
  (gc_push_pull f).u_iInf

lemma push_finset_sup {ι : Type*} (f : X ⟶ Y) (s : Finset ι) (S : ι → Subobject X) :
    push f (s.sup S) = s.sup (fun i => push f (S i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, push_sup, ih]

lemma pull_finset_inf {ι : Type*} (f : X ⟶ Y) (s : Finset ι) (S : ι → Subobject Y) :
    pull f (s.inf S) = s.inf (fun i => pull f (S i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.inf_insert, pull_inf, ih]

end Adjunction

section Composition

@[simp] lemma push_id (S : Subobject X) : push (𝟙 X) S = S := by
  rw [ext_iff]
  simp

@[simp] lemma pull_id (S : Subobject X) : pull (𝟙 X) S = S := by
  rw [ext_iff]
  simp

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Subobject Z) :
    pull (f ≫ g) S = pull f (pull g S) := by
  rw [ext_iff]
  simp

lemma push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Subobject X) :
    push (f ≫ g) S = push g (push f S) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [push_le_iff_le_pull, pull_comp]

@[simp] lemma pull_zero (S : Subobject Y) : pull (0 : X ⟶ Y) S = ⊤ := by
  rw [ext_iff]
  simp

@[simp] lemma push_zero (S : Subobject X) : push (0 : X ⟶ Y) S = ⊥ := by
  rw [← le_bot_iff, push_le_iff_le_pull, pull_zero]
  exact le_top

end Composition

section ImageKernel

lemma push_top (f : X ⟶ Y) : push f ⊤ = imageSubobject f := by
  rw [ext_iff]
  simp only [mem_push, mem_top, true_and, mem_imageSubobject]
  intro; trivial

lemma pull_bot (f : X ⟶ Y) : pull f ⊥ = kernelSubobject f := by
  rw [ext_iff]
  simp only [mem_pull, mem_bot, mem_kernelSubobject]
  intro; trivial

@[simp] lemma push_arrow_top (S : Subobject X) : push S.arrow ⊤ = S := by
  rw [push_top, imageSubobject_mono, mk_arrow]

@[simp] lemma pull_proj_bot (S : Subobject X) : pull S.proj ⊥ = S := by
  rw [ext_iff]
  intro x
  rw [mem_pull, mem_bot, ap_proj_eq_zero]

lemma image_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    imageSubobject (f ≫ g) = push g (imageSubobject f) := by
  rw [← push_top, ← push_top, push_comp]

lemma kernel_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernelSubobject (f ≫ g) = pull f (kernelSubobject g) := by
  rw [← pull_bot, ← pull_bot, pull_comp]

lemma push_le_image (f : X ⟶ Y) (S : Subobject X) : push f S ≤ imageSubobject f :=
  (push_mono f le_top).trans_eq (push_top f)

lemma kernel_le_pull (f : X ⟶ Y) (T : Subobject Y) : kernelSubobject f ≤ pull f T := by
  rw [← pull_bot]
  exact pull_mono _ bot_le

lemma push_eq_bot_iff {f : X ⟶ Y} {S : Subobject X} :
    push f S = ⊥ ↔ S ≤ kernelSubobject f := by
  rw [← le_bot_iff, push_le_iff_le_pull, pull_bot]

lemma pull_eq_top_iff {f : X ⟶ Y} {T : Subobject Y} :
    pull f T = ⊤ ↔ imageSubobject f ≤ T := by
  rw [← top_le_iff, ← push_le_iff_le_pull, push_top]

lemma image_le_iff {f : X ⟶ Y} {T : Subobject Y} :
    imageSubobject f ≤ T ↔ T.Factors f := by
  rw [FM.le_iff, FM.factors_iff]
  simp only [mem_imageSubobject]
  exact ⟨fun h x => h ⟨_, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩

lemma image_le_kernel_iff {f : X ⟶ Y} {g : Y ⟶ Z} :
    imageSubobject f ≤ kernelSubobject g ↔ f ≫ g = 0 := by
  rw [image_le_iff]
  exact kernelSubobject_factors_iff _ _

lemma le_kernel_iff {f : X ⟶ Y} {S : Subobject X} :
    S ≤ kernelSubobject f ↔ S.arrow ≫ f = 0 := by
  rw [← image_le_kernel_iff, imageSubobject_mono, mk_arrow]

lemma push_le_iff {f : X ⟶ Y} {S : Subobject X} {T : Subobject Y} :
    push f S ≤ T ↔ S.arrow ≫ f ≫ T.proj = 0 := by
  rw [← Category.assoc, ← image_le_kernel_iff, ← pull_bot, pull_proj_bot, push]

lemma image_eq_top_iff {f : X ⟶ Y} : imageSubobject f = ⊤ ↔ Epi f := by
  rw [← top_le_iff, FM.le_iff, FM.epi_iff_surjective]
  simp only [mem_top, mem_imageSubobject, true_implies]
  rfl

lemma kernel_eq_bot_iff {f : X ⟶ Y} : kernelSubobject f = ⊥ ↔ Mono f := by
  rw [← le_bot_iff, FM.le_iff, FM.mono_iff_injective]
  simp only [mem_kernelSubobject, mem_bot]
  constructor
  · intro h x y he
    exact sub_eq_zero.mp (h (by rw [map_sub, he, sub_self]))
  · intro h x hx
    exact h (by rw [map_zero, hx])

lemma image_eq_bot_iff {f : X ⟶ Y} : imageSubobject f = ⊥ ↔ f = 0 := by
  rw [← le_bot_iff, image_le_iff, bot_factors_iff_zero]

lemma kernel_eq_top_iff {f : X ⟶ Y} : kernelSubobject f = ⊤ ↔ f = 0 := by
  rw [← pull_bot, pull_eq_top_iff, le_bot_iff, image_eq_bot_iff]

end ImageKernel

section Exchange

lemma push_inf_pull (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    push f (S ⊓ pull f T) = push f S ⊓ T := by
  rw [ext_iff]
  intro y
  simp only [mem_push, mem_inf, mem_pull]
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ht⟩
  · rintro ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨x, ⟨hx, ht⟩, rfl⟩

lemma pull_sup_push (f : X ⟶ Y) (T : Subobject Y) (S : Subobject X) :
    pull f (T ⊔ push f S) = pull f T ⊔ S := by
  rw [ext_iff]
  intro x
  simp only [mem_push, mem_sup, mem_pull]
  constructor
  · rintro ⟨y, hy, _, ⟨z, hz, rfl⟩, he⟩
    exact ⟨x - z, by rw [map_sub, ← he, add_sub_cancel_right]; exact hy, z, hz, sub_add_cancel _ _⟩
  · rintro ⟨w, hw, z, hz, rfl⟩
    exact ⟨ap f w, hw, ap f z, ⟨_, hz, rfl⟩, (map_add _ _ _).symm⟩

lemma push_pull (f : X ⟶ Y) (T : Subobject Y) :
    push f (pull f T) = imageSubobject f ⊓ T := by
  rw [← push_top, ← push_inf_pull, top_inf_eq]

lemma pull_push (f : X ⟶ Y) (S : Subobject X) :
    pull f (push f S) = kernelSubobject f ⊔ S := by
  rw [← pull_bot, ← pull_sup_push, bot_sup_eq]

lemma push_pull_of_le {f : X ⟶ Y} {T : Subobject Y} (h : T ≤ imageSubobject f) :
    push f (pull f T) = T := by rw [push_pull, inf_eq_right.mpr h]

lemma pull_push_of_le {f : X ⟶ Y} {S : Subobject X} (h : kernelSubobject f ≤ S) :
    pull f (push f S) = S := by rw [pull_push, sup_eq_right.mpr h]

/-- Correspondence theorem for subobjects. -/
def pushPullOrderIso (f : X ⟶ Y) :
    Set.Ici (kernelSubobject f) ≃o Set.Iic (imageSubobject f) where
  toFun S := ⟨push f S.1, push_le_image _ _⟩
  invFun T := ⟨pull f T.1, kernel_le_pull _ _⟩
  left_inv S := Subtype.ext (pull_push_of_le S.2)
  right_inv T := Subtype.ext (push_pull_of_le T.2)
  map_rel_iff' {S T} := by
    change push f S.1 ≤ push f T.1 ↔ S.1 ≤ T.1
    rw [push_le_iff_le_pull, pull_push_of_le T.2]

@[simp] lemma pull_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    pull f (push f S) = S := by
  rw [pull_push, kernel_eq_bot_iff.mpr inferInstance, bot_sup_eq]

@[simp] lemma push_pull_of_epi (f : X ⟶ Y) [Epi f] (T : Subobject Y) :
    push f (pull f T) = T := by
  rw [push_pull, image_eq_top_iff.mpr inferInstance, top_inf_eq]

@[simp] lemma push_le_push_iff (f : X ⟶ Y) [Mono f] {S T : Subobject X} :
    push f S ≤ push f T ↔ S ≤ T := by
  rw [push_le_iff_le_pull, pull_push_of_mono]

@[simp] lemma pull_le_pull_iff (f : X ⟶ Y) [Epi f] {S T : Subobject Y} :
    pull f S ≤ pull f T ↔ S ≤ T := by
  rw [← push_le_iff_le_pull, push_pull_of_epi]

lemma push_injective (f : X ⟶ Y) [Mono f] : Function.Injective (push f) :=
  Function.LeftInverse.injective (pull_push_of_mono f)

lemma pull_injective (f : X ⟶ Y) [Epi f] : Function.Injective (pull f) :=
  Function.LeftInverse.injective (push_pull_of_epi f)

lemma push_inf_of_le {f : X ⟶ Y} (S : Subobject X) {T : Subobject X}
    (h : kernelSubobject f ≤ T) : push f (S ⊓ T) = push f S ⊓ push f T := by
  rw [← push_inf_pull, pull_push_of_le h]

lemma pull_sup_of_le {f : X ⟶ Y} (S : Subobject Y) {T : Subobject Y}
    (h : T ≤ imageSubobject f) : pull f (S ⊔ T) = pull f S ⊔ pull f T := by
  rw [← pull_sup_push, push_pull_of_le h]

lemma push_inf (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    push f (S ⊓ T) = push f S ⊓ push f T := by
  rw [← push_inf_pull, pull_push_of_mono]

lemma pull_sup (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    pull f (S ⊔ T) = pull f S ⊔ pull f T := by
  rw [← pull_sup_push, push_pull_of_epi]

lemma push_iInf_of_le [SubobjectComplete C] {ι : Sort*} [Nonempty ι]
    (f : X ⟶ Y) (S : ι → Subobject X) (h : ∀ i, kernelSubobject f ≤ S i) :
    push f (⨅ i, S i) = ⨅ i, push f (S i) := by
  have him : (⨅ i, push f (S i)) ≤ imageSubobject f :=
    iInf_le_of_le (Classical.arbitrary ι) (push_le_image _ _)
  calc
    _ = push f (pull f (⨅ i, push f (S i))) := by
      rw [pull_iInf]
      simp_rw [pull_push_of_le (h _)]
    _ = _ := push_pull_of_le him

lemma pull_iSup_of_le [SubobjectComplete C] {ι : Sort*} [Nonempty ι]
    (f : X ⟶ Y) (T : ι → Subobject Y) (h : ∀ i, T i ≤ imageSubobject f) :
    pull f (⨆ i, T i) = ⨆ i, pull f (T i) := by
  have hker : kernelSubobject f ≤ (⨆ i, pull f (T i)) :=
    le_iSup_of_le (Classical.arbitrary ι) (kernel_le_pull _ _)
  calc
    _ = pull f (push f (⨆ i, pull f (T i))) := by
      rw [push_iSup]
      simp_rw [push_pull_of_le (h _)]
    _ = _ := pull_push_of_le hker

lemma push_iInf [SubobjectComplete C] {ι : Sort*} [Nonempty ι]
    (f : X ⟶ Y) [Mono f] (S : ι → Subobject X) :
    push f (⨅ i, S i) = ⨅ i, push f (S i) :=
  push_iInf_of_le f S fun _ => (kernel_eq_bot_iff.mpr inferInstance).le.trans bot_le

lemma pull_iSup [SubobjectComplete C] {ι : Sort*} [Nonempty ι]
    (f : X ⟶ Y) [Epi f] (S : ι → Subobject Y) :
    pull f (⨆ i, S i) = ⨆ i, pull f (S i) :=
  pull_iSup_of_le f S fun _ => le_top.trans (image_eq_top_iff.mpr inferInstance).ge

end Exchange

section Square

variable {W : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}

lemma push_pull_le_pull_push (h : t ≫ r = l ≫ b) (S : Subobject X) :
    (S.pull t).push l ≤ (S.push r).pull b := by
  rw [← push_le_iff_le_pull, ← push_comp, ← h, push_comp]
  exact push_mono _ (push_pull_le _ _)

lemma push_pull_of_isPullback (h : IsPullback t l r b) (S : Subobject X) :
    (S.pull t).push l = (S.push r).pull b := by
  apply le_antisymm (push_pull_le_pull_push h.w S)
  rw [FM.le_iff]
  simp only [mem_push, mem_pull]
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨z, rfl, rfl⟩ := h.ex_el x y hxy
  exact ⟨z, hx, rfl⟩

end Square

section Iso

lemma push_iso (e : X ≅ Y) (S : Subobject X) : push e.hom S = pull e.inv S := by
  apply push_injective e.inv
  rw [push_pull_of_epi, ← push_comp, e.hom_inv_id, push_id]

lemma pull_iso (e : X ≅ Y) (S : Subobject Y) : pull e.hom S = push e.inv S :=
  (push_iso e.symm S).symm

/-- Transport along an isomorphism. -/
def pushOrderIso (f : X ⟶ Y) [IsIso f] : Subobject X ≃o Subobject Y where
  toFun := push f
  invFun := pull f
  left_inv := pull_push_of_mono _
  right_inv := push_pull_of_epi _
  map_rel_iff' := push_le_push_iff _

@[simp] lemma pushOrderIso_apply (f : X ⟶ Y) [IsIso f] (S : Subobject X) :
    pushOrderIso f S = S.push f := rfl
@[simp] lemma pushOrderIso_symm_apply (f : X ⟶ Y) [IsIso f] (T : Subobject Y) :
    (pushOrderIso f).symm T = T.pull f := rfl

end Iso

section Arithmetic

lemma push_add_le (f g : X ⟶ Y) (S : Subobject X) :
    push (f + g) S ≤ push f S ⊔ push g S := by
  rw [FM.le_iff]
  simp only [mem_push, mem_sup, ap_add]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩

lemma inf_le_pull_add (f g : X ⟶ Y) (T : Subobject Y) :
    pull f T ⊓ pull g T ≤ pull (f + g) T := by
  rw [FM.le_iff]
  simp only [mem_pull, mem_inf, ap_add]
  exact fun h => T.add_mem h.1 h.2

@[simp] lemma pull_neg (f : X ⟶ Y) (T : Subobject Y) :
    pull (-f) T = pull f T := by
  rw [ext_iff]
  intro x
  simp only [mem_pull, ap_neg]
  exact ⟨fun h => by simpa using T.neg_mem h, fun h => T.neg_mem h⟩

@[simp] lemma push_neg (f : X ⟶ Y) (S : Subobject X) :
    push (-f) S = push f S := by
  apply eq_of_forall_ge_iff
  intro
  simp only [push_le_iff_le_pull, pull_neg]

end Arithmetic

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

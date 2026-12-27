module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Splitting complementary pairs of subobjects

`splitProj h`, for `h : IsCompl S T`, is projection onto `S` along `T`.
`splitRet h` lands in `S`.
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

variable {S T : Subobject X}

lemma disjoint_iff_mono_desc :
    Disjoint S T ↔ Mono (biprod.desc S.arrow T.arrow) := by
  rw [_root_.disjoint_iff, ← le_bot_iff, FM.le_iff, FM.mono_iff_injective,
    injective_iff_map_eq_zero]
  simp only [mem_inf, mem_bot, ap_biprod_desc]
  constructor
  · intro h p hp
    apply biprod_ext
    · apply injective_ap S.arrow
      rw [map_zero, map_zero]
      apply h
      refine ⟨arrow_mem _ _, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hp]
      exact T.neg_mem (arrow_mem _ _)
    · apply injective_ap T.arrow
      rw [map_zero, map_zero]
      apply h
      refine ⟨?_, arrow_mem _ _⟩
      rw [eq_neg_of_add_eq_zero_right hp]
      exact S.neg_mem (arrow_mem _ _)
  · rintro h _ ⟨⟨x, rfl⟩, ⟨y,e⟩⟩
    have := congrArg (ap biprod.fst) (h (biPair x (-y)) (by simp [e]))
    simp at this
    rw [this, map_zero]

lemma codisjoint_iff_epi_desc :
    Codisjoint S T ↔ Epi (biprod.desc S.arrow T.arrow) := by
  rw [codisjoint_iff, sup_eq_image_desc, image_eq_top_iff]

lemma isCompl_iff_isIso_desc :
    IsCompl S T ↔ IsIso (biprod.desc S.arrow T.arrow) := by
  rw [isCompl_iff, disjoint_iff_mono_desc, codisjoint_iff_epi_desc, isIso_iff_mono_and_epi]

lemma hom_ext_of_codisjoint (h : Codisjoint S T) {f g : X ⟶ Y}
    (hs : S.arrow ≫ f = S.arrow ≫ g) (ht : T.arrow ≫ f = T.arrow ≫ g) : f = g := by
  have := codisjoint_iff_epi_desc.mp h
  rw [← cancel_epi (biprod.desc S.arrow T.arrow)]
  ext <;> simpa

def splitIso (h : IsCompl S T) : (S : C) ⊞ (T : C) ≅ X :=
  have := isCompl_iff_isIso_desc.mp h
  asIso (biprod.desc S.arrow T.arrow)

def splitRet (h : IsCompl S T) : X ⟶ (S : C) :=
  (splitIso h).inv ≫ biprod.fst

def splitProj (h : IsCompl S T) : X ⟶ X :=
  splitRet h ≫ S.arrow

section
variable (h : IsCompl S T)

@[reassoc]
lemma splitIso_hom : (splitIso h).hom = biprod.desc S.arrow T.arrow := rfl

@[reassoc (attr := simp)]
lemma arrow_splitIso_inv_left : S.arrow ≫ (splitIso h).inv = biprod.inl := by
  rw [← cancel_mono (splitIso h).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    splitIso_hom, biprod.inl_desc]

@[reassoc (attr := simp)]
lemma arrow_splitIso_inv_right : T.arrow ≫ (splitIso h).inv = biprod.inr := by
  rw [← cancel_mono (splitIso h).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    splitIso_hom, biprod.inr_desc]

@[reassoc (attr := simp)]
lemma arrow_splitRet_left : S.arrow ≫ splitRet h = 𝟙 _ := by simp [splitRet]

@[reassoc (attr := simp)]
lemma arrow_splitRet_right : T.arrow ≫ splitRet h = 0 := by simp [splitRet]

instance : Epi (splitRet h) := epi_of_epi_fac (arrow_splitRet_left h)

@[reassoc (attr := simp)]
lemma arrow_splitProj_left : S.arrow ≫ splitProj h = S.arrow := by simp [splitProj]

@[reassoc (attr := simp)]
lemma arrow_splitProj_right : T.arrow ≫ splitProj h = 0 := by simp [splitProj]

@[reassoc (attr := simp)]
lemma splitProj_idem : splitProj h ≫ splitProj h = splitProj h := by
  unfold splitProj; simp

lemma splitProj_add : splitProj h + splitProj h.symm = 𝟙 X := by
  apply hom_ext_of_codisjoint h.codisjoint <;> simp [Preadditive.comp_add]

lemma splitProj_symm : splitProj h.symm = 𝟙 X - splitProj h :=
  eq_sub_of_add_eq' (splitProj_add h)

@[simp]
lemma image_splitProj : imageSubobject (splitProj h) = S := by
  rw [splitProj, image_comp, image_eq_top_iff.mpr inferInstance, push_arrow_top]

end

variable {e : X ⟶ X}

lemma kernel_id_sub_of_idem (h : e ≫ e = e) :
    kernelSubobject (𝟙 X - e) = imageSubobject e := by
  apply le_antisymm
  · rw [FM.le_iff]
    intro x hx
    rw [mem_kernelSubobject, ap_sub, ap_id, sub_eq_zero] at hx
    exact (mem_imageSubobject ..).mpr ⟨x, hx.symm⟩
  · rw [image_le_kernel_iff, Preadditive.comp_sub, Category.comp_id, h, sub_self]

lemma image_id_sub_of_idem (h : e ≫ e = e) :
    imageSubobject (𝟙 X - e) = kernelSubobject e := by
  have k : (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e := by
    rw [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
      Category.id_comp, h, sub_self, sub_zero]
  rw [← kernel_id_sub_of_idem k, sub_sub_cancel]

lemma isCompl_image_kernel (h : e ≫ e = e) :
    IsCompl (imageSubobject e) (kernelSubobject e) := by
  apply IsCompl.of_eq
  · rw [← le_bot_iff, ← kernel_id_sub_of_idem h, FM.le_iff]
    intro x hx
    simp only [mem_inf, mem_kernelSubobject, ap_sub, ap_id, sub_eq_zero] at hx
    exact (mem_bot x).mpr (hx.1.trans hx.2)
  · rw [← image_id_sub_of_idem h, ← top_le_iff, FM.le_iff]
    intro x _
    rw [mem_sup]
    exact ⟨_, (mem_imageSubobject ..).mpr ⟨x,rfl⟩, _, (mem_imageSubobject ..).mpr ⟨x,rfl⟩,
      by rw [ap_sub, ap_id, add_sub_cancel]⟩

lemma image_le_image_idem_iff (f : Y ⟶ X) (h : e ≫ e = e) :
    imageSubobject f ≤ imageSubobject e ↔ f ≫ e = f := by
  rw [← kernel_id_sub_of_idem h, image_le_kernel_iff, Preadditive.comp_sub,
    Category.comp_id, sub_eq_zero, eq_comm]

lemma comm_idem_iff {d : Y ⟶ Y} (he : e ≫ e = e) (hd : d ≫ d = d)
    (f : X ⟶ Y) :
    e ≫ f = f ≫ d ↔
    (imageSubobject e).push f ≤ imageSubobject d ∧
    (kernelSubobject e).push f ≤ kernelSubobject d := by
  rw [← image_id_sub_of_idem he, ← image_comp, ← image_comp,
    image_le_image_idem_iff _ hd, image_le_kernel_iff,
    Preadditive.sub_comp, Category.id_comp, Preadditive.sub_comp, sub_eq_zero]
  constructor
  · intro h; rw [h, Category.assoc, hd]; exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩; rw [b,a]

@[simp]
lemma kernel_splitProj (h : IsCompl S T) : kernelSubobject (splitProj h) = T := by
  rw [← image_id_sub_of_idem (splitProj_idem h), ← splitProj_symm h, image_splitProj]

lemma comm_splitProj_iff (h : IsCompl S T)
    {S' T' : Subobject Y} (h' : IsCompl S' T') (f : X ⟶ Y) :
    splitProj h ≫ f = f ≫ splitProj h' ↔ S.push f ≤ S' ∧ T.push f ≤ T' := by
  rw [comm_idem_iff (splitProj_idem _) (splitProj_idem _)]
  simp only [image_splitProj, kernel_splitProj]

lemma idem_eq_iff {d : X ⟶ X} (he : e ≫ e = e) (hd : d ≫ d = d) :
    e = d ↔ imageSubobject e ≤ imageSubobject d ∧ kernelSubobject e ≤ kernelSubobject d := by
  simpa using comm_idem_iff he hd (𝟙 X)

lemma splitProj_image_kernel (h : e ≫ e = e) :
    splitProj (isCompl_image_kernel h) = e := by
  rw [idem_eq_iff (splitProj_idem _) h, image_splitProj, kernel_splitProj]
  exact ⟨le_rfl, le_rfl⟩

lemma exists_idem_iff (S : Subobject X) :
    (∃ e : X ⟶ X, e ≫ e = e ∧ imageSubobject e = S) ↔ IsComplemented S := by
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨_, isCompl_image_kernel he⟩
  · rintro ⟨T,h⟩; exact ⟨_, splitProj_idem h, image_splitProj h⟩

lemma exists_ret_iff (S : Subobject X) :
    (∃ f, S.arrow ≫ f = 𝟙 _) ↔ IsComplemented S := by
  constructor
  · rintro ⟨f,hf⟩
    have := epi_of_epi_fac hf
    exact (exists_idem_iff S).mp ⟨f ≫ S.arrow,
      by rw [Category.assoc, ← Category.assoc S.arrow, hf, Category.id_comp],
      by rw [image_comp, image_eq_top_iff.mpr inferInstance, push_arrow_top]⟩
  · rintro ⟨T,h⟩; exact ⟨_, arrow_splitRet_left h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

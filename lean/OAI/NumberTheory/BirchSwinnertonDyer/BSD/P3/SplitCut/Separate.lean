module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.SplitCut
open Subobject Preadditive
variable {C : Type*} [Category* C] [Abelian C] {X Y : C}
variable {g f f' : X ⟶ Y} {S T : Subobject Y}

private lemma image_sub {x y : X ⟶ Y} (hx : imageSubobject x ≤ S) (hy : imageSubobject y ≤ S) :
    imageSubobject (x-y) ≤ S := by
  rw [← pull_proj_bot S,pull_bot,image_le_kernel_iff] at hx hy ⊢
  rw [sub_comp,hx,hy,sub_self]

lemma unique (h : S ⊓ T = ⊥) (x : imageSubobject f ≤ S) (y : imageSubobject (g-f) ≤ T)
    (x' : imageSubobject f' ≤ S) (y' : imageSubobject (g-f') ≤ T) :
    f = f' := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff, ← h]
  exact le_inf (image_sub x x') (by simpa using image_sub y' y)

lemma exists_left (h : S ⊓ T = ⊥) (x : imageSubobject g ≤ S ⊔ T) :
    ∃ f, imageSubobject f ≤ S ∧ imageSubobject (g-f) ≤ T := by
  have : Mono (biprod.desc S.arrow T.arrow) :=
    disjoint_iff_mono_desc.mp (disjoint_iff.mpr h)
  rw [sup_eq_image_desc,imageSubobject_mono (biprod.desc ..),image_le_iff,mk_factors_iff] at x
  change ∃ k, k ≫ biprod.desc S.arrow T.arrow = g at x
  obtain ⟨k,rfl⟩ := x
  rw [biprod.desc_eq,comp_add,← Category.assoc,← Category.assoc]
  refine ⟨(k ≫ biprod.fst) ≫ S.arrow,image_le_iff.mpr ((factors_iff ..).mpr ⟨k ≫ biprod.fst,rfl⟩),?_⟩
  rw [add_sub_cancel_left,image_le_iff,factors_iff]
  exact ⟨_,rfl⟩

end BSD.P3.SplitCut

end OAI.NumberTheory.BirchSwinnertonDyer

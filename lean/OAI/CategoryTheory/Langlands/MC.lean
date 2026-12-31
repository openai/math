module

public import OAI.NumberTheory.Langlands.CTensor

/-!
# The cell based at an FB wire

Wrappers around LForm.Cell reframe/tensor taking FB arguments on the nose,
and compatibilities with BL.
-/

@[expose] public section

noncomputable section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac NNReal

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C]
variable {A B : FB C} {P : FG C}

abbrev MC (A : FB C) := (LForm.base A).Cell

namespace MC

open Geometry.Langlands

abbrev embed := (LForm.baseChart A).embed

lemma val_embed (T : BL A) : (embed T).val = Finish.mk T.toForm :=
  congrArg Finish.mk (LForm.reframe_refl T.toForm)

section
variable {L M : LForm P} (h : L = M)

def cast (x : L.Cell) : M.Cell :=
  ⟨x.val, by cases h; exact x.2⟩

lemma gap_cast (x y : L.Cell) : gap (cast h x) (cast h y) = gap x y := by
  cases h
  rfl

lemma dist_cast (x y : L.Cell) : dist (cast h x) (cast h y) = dist x y := by
  cases h
  rfl

end

lemma toForm_act (e : IsoA A B) (x : BL A) :
    (BF.act ((bd C).iso e) x).toForm = x.toForm.reframe ((gen C).iso e) := by
  have eq : bisoGen ((bd C).iso e) = (gen C).iso e := IsoA.ext (bmapGen_bd _)
  rw [BL.toForm_act, eq]

lemma reframe_base (e : IsoA A B) :
    (LForm.base A).reframe ((gen C).iso e) = LForm.base B := by
  simpa using (toForm_act e (BL.base A)).symm

def act (e : IsoA A B) (x : MC A) : MC B :=
  cast (reframe_base e) (LForm.Cell.reframe _ x)

lemma val_act (e : IsoA A B) (x : MC A) :
    (act e x).val = CForm.reframe ((gen C).iso e) x.val := rfl

lemma act_embed (e : IsoA A B) (x : BL A) :
    act e (embed x) = embed (BF.act ((bd C).iso e) x) := by
  apply EBT.Cell.val_injective
  rw [val_act, val_embed, val_embed, CForm.reframe_mk, toForm_act]

lemma act_zero (e : IsoA A B) : act e 0 = 0 := by
  apply EBT.Cell.val_injective
  rw [val_act, EBT.Cell.val_zero, EBT.Cell.val_zero, CForm.reframe_mk, reframe_base]

lemma act_shift (e : IsoA A B) (x) (t) :
    act e (shift x t) = shift (act e x) t :=
  EBT.Cell.val_injective (CForm.reframe_eshift ..)

lemma gap_act (e : IsoA A B) (x y) : gap (act e x) (act e y) = gap x y := by
  rw [act, act, gap_cast, LForm.Cell.gap_reframe]

lemma isometry_act (e : IsoA A B) : Isometry (act e) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [act, act, dist_cast, (LForm.Cell.isometry_reframe _).dist_eq]

variable [LocalCore C] [SemTensor C] [TailTensor C]

def tensor (x : MC A) (y : MC B) : MC (A ⊗ₒ B) :=
  cast (LForm.tensor_base A B) (LForm.Cell.tensor x y)

lemma val_tensor (x : MC A) (y : MC B) :
    (tensor x y).val = CForm.tensor x.val y.val := rfl

lemma tensor_embed (x : BL A) (y : BL B) :
    tensor (embed x) (embed y) = embed (x.tensor y) := by
  apply EBT.Cell.val_injective
  rw [val_tensor, val_embed, val_embed, val_embed, CForm.tensor_mk, BL.toForm_tensor]

lemma tensor_zero : tensor (0 : MC A) (0 : MC B) = 0 := by
  apply EBT.Cell.val_injective
  rw [val_tensor, EBT.Cell.val_zero, EBT.Cell.val_zero, EBT.Cell.val_zero,
    CForm.tensor_mk, LForm.tensor_base]

lemma tensor_shift (x : MC A) (y : MC B) (s t) :
    tensor (shift x s) (shift y t) = shift (tensor x y) (s+t) :=
  EBT.Cell.val_injective (CForm.tensor_eshift ..)

lemma dist_tensor (x x' : MC A) (y y' : MC B) {K H : ℝ≥0}
    (hB : ∀ e, genLen e (gen C B) ≤ K)
    (hA : ∀ e, genLen e (gen C A) ≤ H) :
    dist (tensor x y) (tensor x' y') ≤ √K * dist x x' + √H * dist y y' := by
  rw [tensor, tensor, dist_cast]
  exact LForm.Cell.dist_tensor _ _ _ _ hB hA

end MC
end OAI.CategoryTheory.Langlands

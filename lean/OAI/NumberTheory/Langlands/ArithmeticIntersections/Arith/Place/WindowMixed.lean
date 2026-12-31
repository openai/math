module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Window cuts as images

Any window cut is the reduced image of an integral subobject of the corresponding
factor. The presentation travels well under tensoring, giving compatibility/splitting
between arbitrary left and right window cuts whose specialization behaviour we need
not know.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)

theorem reduce_image {X : R.C} (Y : Sb (v.reduce a b X)) :
    ∃ U : Sb X, (v.reduce a b).sub U = Y := by
  let V := (v.proj a b X).pull Y
  let i := (v.shiftMul (neg_add_cancel b) V.obj).trans (v.shiftUnit V.obj)
  obtain ⟨f, hf⟩ := v.shift_full b (X := v.shift (-b) V.obj) (Y := X) (i.hom ≫ₐ V.incl)
  have h : ((v.shift b).map f).range = V := by
    rw [hf, i.hom_epic.range_seq, Sb.range_incl]
  have exact' : (v.reduce a b).RightExact := R.rightExact_right _
  refine ⟨f.range, ?_⟩
  rw [exact'.sub_range, ← (v.proj_epic a b _).range_seq, ← proj_nat, Mor.range_seq, h]
  exact (v.proj_epic a b _).push_pull Y

variable (A B : R.Bundle)

theorem assoc_image (U : Sb A.obj) (V : Sb B.obj) :
    (tAssoc A.obj B.obj (v.window a b)).hom.push
      ((v.reduce a b).sub (U.tensor V)) = U.tensor ((v.reduce a b).sub V) := by
  simpa only [Sb.tensor_top] using! U.assoc_push_tensor V (⊤ : Sb (v.window a b))

theorem swap_image (U : Sb A.obj) (V : Sb B.obj) :
    (tSwapRight A.obj (v.window a b) B.obj).hom.push
      (((v.reduce a b).sub U).tensor V) = (v.reduce a b).sub (U.tensor V) := by
  have h (X Y Z : R.C) (x : Sb X) (y : Sb Y) (z : Sb Z) :
      (tSwapRight X Y Z).hom.push ((x.tensor y).tensor z) = (x.tensor z).tensor y := by
    rw [← x.range_incl, ← y.range_incl, ← z.range_incl]
    simp only [← Mor.range_tensor]
    rw [← Mor.range_seq, tSwapRight_nat, (tSwapRight ..).hom_epic.range_seq]
  simpa only [Sb.tensor_top] using! h _ _ _ U (⊤ : Sb (v.window a b)) V

theorem lft_image (U : Sb A.obj) :
    v.lft a b A B ((v.reduce a b).sub U) = (v.reduce a b).sub (U.tensor ⊤) := by
  rw [lft, ← Sb.tensor_top, swap_image]

theorem rgt_image (V : Sb B.obj) :
    v.rgt a b A B ((v.reduce a b).sub V) = (v.reduce a b).sub ((⊤ : Sb A.obj).tensor V) := by
  rw [rgt, ← Sb.top_tensor, ← assoc_image v a b A B, ← Mor.seq_push]
  simp

theorem via_lft_image (U : Sb A.obj) :
    v.lft a b A B ((v.reduce a b).sub U) =
      (tAssoc A.obj B.obj (v.window a b)).inv.push (U.tensor ⊤) := by
  rw [lft_image, ← (v.reduce a b).sub_top (X := B.obj), ← assoc_image v a b A B, ← Mor.seq_push]
  simp

theorem via_rgt_image (V : Sb B.obj) :
    v.rgt a b A B ((v.reduce a b).sub V) =
      (tSwapRight A.obj (v.window a b) B.obj).hom.push
        ((⊤ : Sb (v.reduce a b A.obj)).tensor V) := by
  rw [rgt_image, ← (v.reduce a b).sub_top (X := A.obj), swap_image v a b A B]

theorem lft_split (X : Sb (v.reduce a b A.obj)) {Y Y' : Sb (v.reduce a b B.obj)}
    (h : Y ⊔ Y' = ⊤) :
    (v.lft a b A B X ⊓ v.rgt a b A B Y) ⊔ (v.lft a b A B X ⊓ v.rgt a b A B Y') =
      v.lft a b A B X := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  obtain ⟨U, rfl⟩ := v.reduce_image a b X
  rw [via_lft_image]
  conv_lhs => rw [← h, Sb.tensor_sup, Mor.push_sup]
  simp only [rgt, ← Sb.top_tensor]
  apply sup_le_sup
  all_goals
    exact le_inf (Mor.push_mono _ (Sb.tensor_mono le_rfl le_top))
      (Mor.push_mono _ (Sb.tensor_mono le_top le_rfl))

theorem rgt_split (Y : Sb (v.reduce a b B.obj)) {X X' : Sb (v.reduce a b A.obj)}
    (h : X ⊔ X' = ⊤) :
    (v.lft a b A B X ⊓ v.rgt a b A B Y) ⊔ (v.lft a b A B X' ⊓ v.rgt a b A B Y) =
      v.rgt a b A B Y := by
  apply le_antisymm (sup_le inf_le_right inf_le_right)
  obtain ⟨V, rfl⟩ := v.reduce_image a b Y
  rw [via_rgt_image]
  conv_lhs => rw [← h, Sb.sup_tensor, Mor.push_sup]
  simp only [lft, ← Sb.tensor_top]
  apply sup_le_sup
  all_goals
    exact le_inf (Mor.push_mono _ (Sb.tensor_mono le_rfl le_top))
      (Mor.push_mono _ (Sb.tensor_mono le_top le_rfl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

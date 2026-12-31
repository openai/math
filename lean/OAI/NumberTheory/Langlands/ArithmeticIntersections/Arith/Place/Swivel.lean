module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Propagating a morphism in a window past a spectator. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands
open scoped Ac
variable {R : Arith} (v : R.Place) (a b : ℝ) (A D E : R.Bundle)

abbrev swivel := tSwapRight A.obj (v.window a b) E.obj

def roll (f : Mor (v.reduce a b A.obj) (v.reduce a b D.obj)) :
    Mor (v.reduce a b (A.tensor E).obj) (v.reduce a b (D.tensor E).obj) :=
  (v.swivel a b A E).inv ≫ₐ (f ⊗ₐ aid E.obj) ≫ₐ (v.swivel a b D E).hom

theorem roll_run {W : R.Bundle}
    {f : Mor (v.reduce a b A.obj) (v.reduce a b D.obj)}
    {g : Mor D.obj W.obj} {h : Mor A.obj W.obj}
    (k : f ≫ₐ (v.reduce a b).map g = (v.reduce a b).map h) :
    v.roll a b A D E f ≫ₐ (v.reduce a b).map (g ⊗ₐ aid E.obj) =
      (v.reduce a b).map (h ⊗ₐ aid E.obj) := by
  unfold roll
  rw [Mor.seq_assoc, Mor.seq_assoc]
  erw [← tSwapRight_nat g (aid (v.window a b)) (aid E.obj), ← Mor.seq_assoc (f ⊗ₐ _)]
  rw [tMap_seq_tMap,Mor.aid_seq]
  erw [k,tSwapRight_nat h (aid (v.window a b)) (aid E.obj)]
  simp [swivel]
  rfl


variable (f : Mor (v.reduce a b A.obj) (v.reduce a b D.obj))

theorem push_roll_lft (X) :
    (v.roll a b A D E f).push (v.lft a b A E X) = v.lft a b D E (f.push X) := by
  rw [lft, lft, ←Sb.tensor_top, ←Sb.tensor_top, roll, ← Mor.seq_push]
  simp [Mor.seq_push, Sb.push_tensor]

theorem push_roll_rgt (Y) :
    (v.roll a b A D E f).push (v.rgt a b A E Y) ≤ v.rgt a b D E Y := by
  obtain ⟨V,rfl⟩ := v.reduce_image a b Y
  rw [via_rgt_image, via_rgt_image, roll, ←Mor.seq_push]
  simp [Mor.seq_push, Sb.push_tensor]
  exact Mor.push_mono _ (Sb.tensor_mono le_top le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

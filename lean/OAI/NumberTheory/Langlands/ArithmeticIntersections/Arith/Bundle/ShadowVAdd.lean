module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations

/-!
Separating the line factor in a bundle shadow.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle) {p : R.UnitForm}

theorem shadow_vadd {L : Form A.gen} (h : p ≤ 0) (hL : L ≤ A.form) :
    A.shadow (p +ᵥ L) =
      (tRUnit A.obj).hom.push ((A.shadow L).tensor (R.unit.shadow p)) := by
  rw [Form.vadd_def', ← A.shadow_tensor _ hL h]
  refine ((A.tensor R.unit).push_shadow ?_ _ _ _ A.map_tRUnit_hom).symm
  rw [← tensor_form]
  exact Form.tensor_mono hL h

theorem shadow_vadd_self (h : p ≤ 0) :
    A.shadow (p +ᵥ A.form) =
      (tRUnit A.obj).hom.push ((tLeft A.obj).sub (R.unit.shadow p)) := by
  rw [A.shadow_vadd h le_rfl, shadow_self, Sb.top_tensor]

def quotShadowVAdd (h : p ≤ 0) :
    IsoA (A.shadow (p +ᵥ A.form)).quot (A.obj ⊗ₒ (R.unit.shadow p).quot) := by
  have ht := (R.unit.shadow p).short
  have e := TensorRightExact.tLeft_rightExact A.obj ht.exact ht.epic
  apply ((tRUnit A.obj).hom_epic.seq (A.shadow (p +ᵥ A.form)).short.epic).iso e.2
  rw [Mor.ker_seq, Sb.ker_proj, shadow_vadd_self _ h, (tRUnit A.obj).hom_monic.pull_push]
  exact e.1.range

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations

/-! # Lattice properties of negative line action -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X : R.C} {a b c : R.UnitForm}

theorem Form.deg_vadd_unit (a : R.UnitForm) {P : R.G} (L : Form P) :
    (a +ᵥ L).deg = L.deg + a.deg * R.rank P := by
  rw [vadd_def, deg_reframe, deg_tensor, R.rank_unit, one_mul]

namespace Tint

open CategoryTheory.Langlands

open Form

theorem of_le (hab : a ≤ b) (hb : b ≤ 0) (U : Sb X) : a.eclipse U ≤ b.eclipse U :=
  eclipse_mono hab hb le_rfl

theorem lub (ha : a ≤ 0) (hb : b ≤ 0) (h : IsLUB {a, b} c) (U : Sb X) :
    c.eclipse U = a.eclipse U ⊔ b.eclipse U := by
  simp only [eclipse, R.unit.shadow_lub ha hb h, Sb.sup_tensor, Mor.push_sup]

theorem unit (a : R.UnitForm) :
    a.eclipse ⊤ = R.unit.shadow a := by
  rw [eclipse]
  erw [tLUnit_tUnit]
  exact Sb.runit_push_tensor _

theorem top_glb (ha : a ≤ 0) (hb : b ≤ 0) (h : IsGLB {a, b} c) (X : R.C) [IsBundle X] :
    c.eclipse (⊤ : Sb X) = a.eclipse ⊤ ⊓ b.eclipse ⊤ := by
  simp only [eclipse, R.unit.shadow_glb ha hb h, Sb.tensor_top,
    (R.exact_right X).sub_inf, (tLUnit X).hom_monic.push_inf]

end Tint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

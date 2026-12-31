module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-!
# Degree on shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

@[simp] theorem Form.deg_shift {P : R.G} (L : Form P) (v : R.Place) (a : ℝ) :
    (L.shift v a).deg = L.deg + v.weight * a * R.rank P := by
  rw [shift, vadd_def, deg_reframe, deg_tensor, v.path_deg, R.rank_unit, one_mul]

@[simp] theorem Bundle.deg_shift (A : R.Bundle) (v : R.Place) (a : ℝ) :
    (A.shift v a).deg = A.deg + v.weight * a * A.rank := by
  simpa only [shift_form, deg_form] using! A.form.deg_shift v a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

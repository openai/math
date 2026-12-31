module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-! Lipschitz bound for the map on forms. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace AddMap.Affine

open scoped Ac

variable {R S : Arith} {m : AddMap R S} {a b : ℝ} {P : R.G}

theorem form_degree (h : m.Affine a b) (L : Form P) :
    (m.form L).deg = a * L.deg + b * R.rank P := by
  rw [form, Bundle.deg_form]
  simpa only [← L.rep.rank_eq_rk] using! h L.rep.obj

theorem lipschitz_form (h : m.Affine a b) (P : R.G) :
    LipschitzWith (a.toNNReal + 1) (m.form (X := P)) := by
  apply Form.lipschitz_of_mono _ _ m.form_mono
  intros
  rw [h.form_degree, h.form_degree, add_sub_add_right_eq_sub, mul_sub]

theorem uniformContinuous_form (h : m.Affine a b) (P : R.G) :
    UniformContinuous (m.form (X := P)) :=
  (h.lipschitz_form P).uniformContinuous

end AddMap.Affine

theorem Map.uniformContinuous_form {R S : Arith} (m : Map R S) (P : R.G) :
    UniformContinuous (m.form (X := P)) := by
  have h : m.Affine 1 0 := fun X => by simp [m.deg_eq]
  exact h.uniformContinuous_form P

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

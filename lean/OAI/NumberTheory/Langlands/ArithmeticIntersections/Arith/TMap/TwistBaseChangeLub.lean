module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.TwistBaseChange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations

/-!
# LUB and degree for twists along a tensor map
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

variable {R S : Arith} (m : TMap R S)

theorem lub_twist (D E F : R.Twist) (h : IsLUB {D.form, E.form} F.form) :
    IsLUB {(m.twist D).form, (m.twist E).form} (m.twist F).form :=
  Form.lub_reframe (m.isLUB_form h) _

theorem deg_twist {c : ℝ} (h : ∀ X, S.deg (m.c X) = c * R.deg X) (D : R.Twist) :
    (m.twist D).deg = c * D.deg := by
  change ((m.form D.form).reframe _).deg = _
  rw [Form.deg_reframe, AddMap.form, Bundle.deg_form]
  exact h _

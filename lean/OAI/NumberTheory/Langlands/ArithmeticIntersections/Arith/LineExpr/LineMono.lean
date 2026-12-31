module

public import OAI.NumberTheory.Langlands.LineExpr
import OAI.NumberTheory.Langlands.LineNear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! Monotonicity of line expressions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr

variable {ι : Type} {C : Ac.{0}} {R : Arith} {X : C}
    (e : LineExpr ι X) (F : AF C R.B)

@[simp] theorem eval_zero : e.eval F 0 = (F.bundle X).form := by
  induction e with
  | wire => rw [eval]
  | shift _ _ ih => rw [eval, Pi.zero_apply, zero_vadd, ih]
  | bip _ _ ih ih' => rw [eval, ih, ih', AF.bipForm_wire]

theorem eval_mono : Monotone (fun l => e.eval F l) := by
  intro l l' h
  change e.eval F l ≤ e.eval F l'
  induction e with
  | wire => rw [eval, eval]
  | shift i _ ih => rw [eval, eval]; exact Form.vadd_mono (h i) ih
  | bip _ _ ih ih' =>
    rw [eval, eval]
    exact Form.reframe_mono (Form.bip_mono ih ih') _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr

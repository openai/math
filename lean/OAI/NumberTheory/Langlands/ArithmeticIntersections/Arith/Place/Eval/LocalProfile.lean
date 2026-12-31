module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCoreInst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Integral

/-!
# Local evaluation profiles are slopes
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} [v.Central] (e : v.Eval)

theorem h_eq_trace (X : v.Tors) :
    e.length.h X = e.trace (v.forget X) := by
  funext d
  rw [← Length.sb_tau_ker, v.len_ker_tau]
  rfl

theorem profile_eq_slope (X : v.Tors) :
    e.length.profile X = e.slope (v.forget X) := by
  funext t
  let : e.length.DepthBounded := inferInstanceAs (evlen e.asLocal).DepthBounded
  rw [slope, ← e.h_eq_trace,
    ((e.length.hasDerivWithinAt_h X (le_max_right t 0)).mono Set.Ioi_subset_Ici_self).derivWithin
      (uniqueDiffWithinAt_Ioi _)]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

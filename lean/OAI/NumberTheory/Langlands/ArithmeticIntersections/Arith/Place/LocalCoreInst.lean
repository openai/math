module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailTors
public import OAI.NumberTheory.Langlands.LocalCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Local model core at a central place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : Place R)

theorem eval_tailT (e : v.Eval) (X : R.C) [IsBundle X] (d : ℝ) :
    e.length (v.tailT d X) = max d 0 * R.rk X := by
  change e.len (v.reduce (-d) 0 X) = _
  simp [width]

variable [v.Central]

instance : LocalCore v.Tors where
  Ω := v.Eval
  μ := v.law
  ev := Eval.length
  continuous X := Eval.continuous_len v (v.forget X)
  mean X := by exact v.integral_len (v.forget_local X)
  torsion X := by
    obtain ⟨d,h⟩ := v.forget_local X
    exact ⟨d,(v.forget_killed_iff h.1 X).mp h⟩
  bounded X := by
    obtain ⟨A,p,ha,hp⟩ := R.cover' (v.forget X)
    let : IsBundle A := ⟨ha⟩
    refine ⟨R.rk A, fun e t ht => ?_⟩
    have h : ((v.tailT t).map p).Epic := (v.reduce_rightExact (-t) 0).map_epic hp
    rw [v.len_ker_tau, mul_comm]
    simpa only [eval_tailT, max_eq_left ht] using e.length.epic_le h

def Eval.asLocal {v : Place R} [v.Central] (e : v.Eval) : Langlands.Eval v.Tors := e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

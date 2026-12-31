module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Measure-preserving restriction of evaluations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

class EvalMPAPI : Prop where
  eval_mp {R S : Arith} (m : Map R S) {v w} (h : m.place v = w) :
    MeasurePreserving (m.eval v w) w.law v.law
  eval_len {R S : Arith} (m : Map R S) {v w} (h : m.place v = w) (e : w.Eval) (X) :
    (m.eval v w e).len X = e.len (m.c X)

namespace Map
export EvalMPAPI (eval_mp eval_len)

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

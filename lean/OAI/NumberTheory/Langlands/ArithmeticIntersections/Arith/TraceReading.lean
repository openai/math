module

public import OAI.NumberTheory.Langlands.PointReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

/-!
# Reading on a window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


class TraceReading (R : Arith) : Prop where
  trace_reading {v : R.Place} (e : v.Eval) (t : ℝ) : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.IsReading fun X => e.trace X t

namespace Place.Eval
export TraceReading (trace_reading)
end Place.Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

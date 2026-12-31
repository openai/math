module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceReading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalReading

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

instance (R : Arith) [TraceKit R] : TraceReading R where
  trace_reading e := e.read_trace

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

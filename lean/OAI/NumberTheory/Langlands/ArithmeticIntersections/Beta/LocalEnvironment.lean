module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailTensorInst
public import OAI.NumberTheory.Langlands.LocalSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalComplete
import OAI.Logic.Langlands.SampleClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Arith

public theorem localEnvironment {R : Arith} [Complete R] [SlopeTensor R]
    (v : R.Place) [v.Central] :
    LengthComplete v.Tors ∧ ∀ e : v.Eval, Nonempty e.asLocal.Sample :=
  ⟨inferInstance, fun e => EvalSampleKit.exists_sample e.asLocal⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

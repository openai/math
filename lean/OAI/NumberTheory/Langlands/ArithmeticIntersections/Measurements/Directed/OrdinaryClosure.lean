module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.FinalClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.TransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-! # Arithmetic directed prices without ribbons -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Arith OC

theorem ordinaryPricesAPI : OrdinaryPricesAPI := by
  have := pricesAPI
  have := baseAPI
  have := pathAPI
  have := transport
  have := EvalMPAPI.proved
  have := separationTransport
  exact ordinaryPrices_of
     (fun R _ => SlopeTensor.proved R)
     (fun _ _ => inferInstance)
     (fun _ _ => inferInstance)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

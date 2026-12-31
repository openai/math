module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Delivery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.Jensen.GraphedClosure
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.Logic.Langlands.SampleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Delivery closure

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel


theorem delivery : Delivery := by
  have := Jensen.GraphedAPI.proved
  have := paintAPI
  have := LMS.completionTheory.{0}
  have closed : ∀ p : Nat.Primes, IsAlgClosed (Ground p) := fun _ => inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, Arith.SlopeTensor.proved,
    closed, fiberTheorem_of closed⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

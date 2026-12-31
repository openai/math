module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion.PassProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveFormCompletion.ExistenceClosure

/-! Closure: persistence in form completion. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem CompletionPersistenceAPI.proved : CompletionPersistenceAPI := by
  exact @FormCompletion.persistence FormTorsionCompleteAPI.proved

public theorem FormCompletionAPI.proved : FormCompletionAPI := by
  exact @FormCompletionAPI.mk HaveFormCompletion.proved
    CompletionPersistenceAPI.proved FormTorsionCompleteAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

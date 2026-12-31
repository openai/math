module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Theorem.PortableStatement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.RoomAll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine.EngineClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitRetAPI.LimitRetClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

/-- Strengthening of `theorem_portable.same` allowing prescription
at **all** old places, even simultaneously. (`V` can even be empty.) -/
theorem portable_all {R S L : Arith} [Compatible R] [Full S] [Trimmed S]
    {I : Type} {U : UFrame I} [U.CI] {s : Map S L} (l : ALim U (fun _ => R) s)
    {A : R.Bundle} {B : S.Bundle}
    (b : Bridge l.pass (fun _ => A) B) {V : Set R.Place} :
    Sizes S → Escapes V → Accessible B → Correctable B A.slope (copies l.pass Set.univ) := by
  have := Engine.proved
  have := PlaceBridgeAPI.proved
  have := GoodModelAPI.proved
  have := FormCompleteAPI.proved
  have := LimitRetAPI.proved
  have := FormCompleteAPI.limit l
  have := LimitRetAPI.diagRet l
  intro hs h a
  rw [← law_copy b]
  exact Engine.correct hs (h.room_all _) a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

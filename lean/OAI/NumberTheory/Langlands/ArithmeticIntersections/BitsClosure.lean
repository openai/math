module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Evaluation.RealizationStatement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.RealizationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI.QevalClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QExtendClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.RevalueClosure

/-!
# Evaluation and pasting
Paper 1 realization:Q:eval.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem evaluation_and_pasting {R : Arith} {Λ} (hc : R.EC Λ)
    (hr : ∃ w : ℕ → R.Place, Pairwise fun i j => (w i).Coprime (w j))
    (v : R.Place) :
    ∃ (_ : LMS.CompletionTheory.{0}) (_ : LMS.RevalueAPI.{0})
      (_ : LMS.HaveSections.{0,0}), Bits.Evaluation v Λ := by
  have := Arith.ReflectionAPI.proved
  have := Arith.ECClosure.hullAPI
  have := qExtendAPI
  have := QevalAPI.proved
  have := LMS.completionTheory.{0}
  exact ⟨inferInstance, inferInstance, inferInstance, Bits.evaluation_of hc hr v⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections

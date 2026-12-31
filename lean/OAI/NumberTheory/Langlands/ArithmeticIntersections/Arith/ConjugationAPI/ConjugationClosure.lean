module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure

/-! # Conjugation closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ConjugationAPI.proved : ConjugationAPI := by
  have := LiftAPI.proved
  exact ⟨fun _ _ _ => Conjugation.conjugate .., Conjugation.strong_iff⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

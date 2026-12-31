module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinCompare
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.FiniteArtinClosure
import OAI.NumberTheory.Langlands.Explicit.Uniqueness

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem artinComparison : ArtinComparison := by
  exact @ArtinComparison.of_theories finiteArtinTheory artinTheory Explicit.uniqueness

end OAI.NumberTheory.Langlands.ArithmeticIntersections

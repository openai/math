module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Manuscript
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ExactProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.PNT.Hecke

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveTapeExact.proved : HaveTapeExact := by
  have := HaveTapeDepth.proved
  have := HaveTapeRank.proved
  have := PNT.primeTheorem
  exact tapeExactProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections

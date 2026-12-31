module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinResultAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinResult
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.FiniteArtinClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- P1 uni:artin, uni:regular. For either construction of a Lie wave. -/
theorem IsLieWave.artinResult {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S h} {W : LieWave Gal(K/ℚ)} (hw : IsLieWave S h W)
    (hm : MatchesFrob K S h) : ArtinResult W := by
  have := artinTheory
  have := finiteArtinTheory
  have := ParamFamily.inductionTheoryClosed
  have := LocalWeil.indFiniteAPI
  have := artinComparison
  exact ArtinResult.of_theories hw hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections

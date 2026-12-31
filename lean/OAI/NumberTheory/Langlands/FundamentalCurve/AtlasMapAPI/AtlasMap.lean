module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMap
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMapProof

/-!
# Closure: AtlasMapAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem AtlasMapAPI.proved : AtlasMapAPI := by
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  exact @atlasMapAPI TapeMap.PhaseAPI.proved (fun _ _ => inferInstance) (fun B _ => B.valid_P)

end OAI.NumberTheory.Langlands.FundamentalCurve

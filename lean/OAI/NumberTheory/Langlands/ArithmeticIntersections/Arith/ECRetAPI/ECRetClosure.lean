module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.HelixProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure

/-! # ECRetAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ECRetAPI.proved : ECRetAPI := by
  have := ReflectionAPI.proved
  have := ECClosure.hullAPI
  exact ⟨Helix.hasRet, fun h _ hm => Helix.wind h hm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

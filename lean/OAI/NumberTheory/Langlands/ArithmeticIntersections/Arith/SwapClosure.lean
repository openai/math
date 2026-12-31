module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpectatorLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Float.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpectatorReturn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal

/-!
# Solving spectator involutions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- The involution law over an EC arithmetic with descent and integral slide. -/
public theorem swapLaw {R : Arith} (h : R.DescentScope) (g : R.SlideLaw) : R.SwapLaw := by
  have f := @Float.finish R descentAPI HaveTiltTrick.proved ChargeTensorAPI.proved
    wireLiftAPI Elim.wrapAPI h g
  exact @Funded.swapLaw HullAPI.proved R f h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

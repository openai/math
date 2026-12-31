module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaLast
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI.Sharp

/-! Closure of GammaAPI. Depends on upstream closures. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem GammaAPI.proved : GammaAPI := by
  have := ActiveTapeAPI.proved
  have := ChargeTensorAPI.proved
  have := HaveTiltTrick.proved
  have := KernelAPI.proved
  have := SharpAPI.proved
  exact GammaAPI.template

end OAI.NumberTheory.Langlands.FundamentalCurve

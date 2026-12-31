module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.KiteAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.KiteGauge
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure

/-! Closure for KiteAPI. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith FundamentalCurve Tower Level

attribute [local instance]
  HaveSpectrum.proved BasedLifts.proved BasedUniqueAPI.proved BasedTestAPI.proved
  ResolutionAPI.proved_false TowerCompletionAPI.proved LevelCoverAPI.proved

public theorem KiteAPI.proved : KiteAPI := by
  exact KiteAPI.of Level.hasPlacements

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

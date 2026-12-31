module

public import OAI.NumberTheory.Langlands.Efficiency
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.Split
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.SweepLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith

public theorem EfficiencyAPI.proved : EfficiencyAPI := by
  exact {
    fixed ht := by
      have := HaveTapeDepth.proved
      have := EvalRank.proved
      exact Eff.fixed ht
  }

public theorem SplitAPI.proved : SplitAPI := by
  exact {
    toEfficiencyAPI := EfficiencyAPI.proved
    split ht _ _ _ hy hz hle _ _ h := by
      have := HaveTapeDepth.proved
      exact Eff.split_band ht hy hz h hle
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

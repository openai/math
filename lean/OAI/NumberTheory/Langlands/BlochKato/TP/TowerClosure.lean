module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HaveEdgeCosts.TowerAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.TowerProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePureJumpClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTailsClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

/-!
# Assembly with upstream closures

Subject to completion of the imports
and final audit; especially wave theory and pure-jump theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

theorem haveEdgeCosts : HaveEdgeCosts := by
  exact @EdgeCalc.valid _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.waveTheory _root_.OAI.NumberTheory.Langlands.FundamentalCurve.havePureJump _root_.OAI.NumberTheory.Langlands.FundamentalCurve.haveTails _root_.OAI.NumberTheory.Langlands.FundamentalCurve.haveWave

end OAI.NumberTheory.Langlands.BlochKato.TP

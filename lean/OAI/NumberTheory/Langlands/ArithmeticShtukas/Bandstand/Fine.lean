module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Traction
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Fees
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Cast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.ReelUp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
public import OAI.NumberTheory.Langlands.BaseAmbient

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Compression Pulse

theorem fine
    [HaveTiltTrick] [SecantAPI] [HaveDiagLength]
    [∀ R : Arith, R.Excess] [DeviationAPI] [SpCylAPI] [GLift.CueAPI]
    [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
    [HaveContact] [HaveRestoration] [RankQuotients.{0}] [EvalRank] [ChamberGrade] [HaveCanSpec]
    [HaveAtlas] [LevelSourceAPI] [TowerCompletionAPI] :
    InterpolationAPI := by
  constructor
  intro _ _ _ B _ _ _ T _ _ _ _ _ _ _ _ _ _ _ _ P _ _ _ hf _ _ S hs
  have := (T.levelLock S).canFold
  have := hf.lift
  intro _ _ _ _ _ _ _ _ _ _ d
  exact d.interpolate (d.cast (Daybook.traction hs P) d.fees)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

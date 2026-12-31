module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.RailTrial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.Punch
public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Restricted

/-! Assemble a Ticket. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

open ArithmeticIntersections Arith Watch Tower Level

variable [HaveResidual] [HaveSpectrum] [HavePaid]
    [ResolutionAPI false] [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI]
    [RegularResolutionAPI] [TowerRegularAPI] [TowerCompletionAPI]
    [RankQuotients.{0}] [ChamberGrade] [EvalRank] [RangeAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] [SlopeTensor B.R]
    [∀ v, (B.compact v).canSpec.Good] {T : Tower B} [T.Valid]
    {W : WireClass B.R} {U : B.R.wires.Sub} {D : Carriage T W U}

public theorem assembleTicket (r : D.Ready) : D.Ticket := by
  have reg : U.Regular :=
    r.fixed ▸ LevelRegularFixAPI.regular_fix T.D (TowerRegularAPI.regular_full T)
      T.complete.scales _
  have := (W.horiz_good reg false (by simp)).dense
  exact D.punch r D.laws (trials r.paid D.laws)

end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

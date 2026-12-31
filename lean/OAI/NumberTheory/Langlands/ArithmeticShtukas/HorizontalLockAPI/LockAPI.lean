module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.InSub
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

/-! Horizontal property on flags fixed at a lock containing the Artin level. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections Arith FundamentalCurve

class HorizontalLockAPI : Prop where
  horizontal {B : Base} [B.Valid] [HaveSun] [B.R.Full] [B.R.GroupingKit]
    {K : LabelKit} {N : Sky K B.R} [N.Grouped] (G : GLift N) [G.Good]
    {T : Tower B} [T.Valid] (L : T.Lock) (E : GField)
    (h : L.H ≤ (GalCompact.artin T.K E).ker) :
      Horizontal B N E (G.InSub L.ambient.range)

end OAI.NumberTheory.Langlands.ArithmeticShtukas

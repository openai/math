module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Printed

/-! Stamps using the horizontal translation theorem. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith

public theorem stampAPI [HaveGroupingKit] [HaveCanSpec] [TwistAPI] :
    Toric.StampAPI where
  printed pos h l ok := printed pos h l (TwistAPI.translation h ok)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CommonTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Cover
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic

/-! The common cover theorem. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem CommonCover.proved : CommonCover := by
  exact @common_of _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.haveBase HaveTower.proved LieQuotientSeparationAPI.proved
    HaveScalarClosure.proved HaveCurve.proved enoughParam HaveCoverClauses.proved
    (@HaveComponent.component HaveComponent.proved)

end OAI.NumberTheory.Langlands.FundamentalCurve

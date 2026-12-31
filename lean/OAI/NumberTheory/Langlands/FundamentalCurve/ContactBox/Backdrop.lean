module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEdgeTheorem
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Conclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactArc.CompactArc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure

/-! Closure target: realized edge tests. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ContactBox ArithmeticIntersections.Arith

public theorem ContactBox.Backdrop.proved : Backdrop := by
  have : ContactBox.Projector := by
    have := LMS.completionTheory.{0}
    exact ⟨HaveMixed.proved, HaveCompactArc.proved, LevelSourceAPI.proved, HaveCanSpec.proved,
      EvalRank.proved, ChamberGrade.proved, EvalExtreme.proved, inferInstance, LMS.dichotomyAPI,
      LMS.convolutionAPI⟩
  exact ⟨this,HaveAtlas.proved,JetLevelAPI.proved,rectangleTheory,HaveTiltTrick.proved,haveRoll⟩

end OAI.NumberTheory.Langlands.FundamentalCurve

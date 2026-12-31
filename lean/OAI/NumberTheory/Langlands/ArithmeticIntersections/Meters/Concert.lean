module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Troupe
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.OC.PrimeActClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.RealizationClosure
import OAI.ArithmeticGeometry.Langlands.RecoveryClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Digit.CatalystClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.RowClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.HelpersProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.WPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.RealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.AtomClosure
import OAI.NumberTheory.Langlands.Jensen.DebtClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpLensClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MeterClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.RealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.LabelCat.LabelCatClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Funded
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PressFormation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlowProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GalaStep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ShowProof

/-!
# Festival activation
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Arith Measurements

attribute [local instance]
  haveSun EvalRank.proved EvalExtreme.proved haveGroupingKit
  Directed.ordinaryPricesAPI
  qAPI LMS.completionTheory LMS.jTheory LMS.dichotomyAPI
  Digit.api Digit.catalystAPI Digit.rowAPI boxBranchAPI
  Literal.helpers scanAPI
  Patchwork.atomAPI Harp.harpAtomAPI Reel.paintAPI
  readingGlow cueAPI
  fullMeterMotion fullLightsAPI
  Jensen.debtTransfer Reel.CarryingAPI.proved
  Node.settlement OC.havePrimeAct recoveryAPI

theorem troupe [VerticalSystem] [WP.Results] : Troupe := by
  have group : ∀ R : Arith, Full R → R.Grouping ∧ R.GroupingEval :=
    fun _ _ => ⟨inferInstance,inferInstance⟩
  have := hasPresses (by intros; infer_instance)
    Patchwork.tariffWorks LMS.convolutionAPI LabelCat.available
  obtain ⟨S,t⟩ := Entropy.Comparison.exists_schedule
  have := funded (by intros; infer_instance) (by intros; infer_instance) ⟨S,t⟩
  have := showAPI LMS.convolutionAPI
  have := festival group (by
    intros B _ _ _ R _ m _ _
    exact regularity ..)
  constructor
  case group => intros; infer_instance
  case avail => exact LabelCat.available
  all_goals infer_instance

theorem haveTroupe : ∃ (_ : VerticalSystem) (_ : HaveSun), Troupe := by
  obtain ⟨v,h⟩ := WP.complete
  exact ⟨v, haveSun, troupe⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

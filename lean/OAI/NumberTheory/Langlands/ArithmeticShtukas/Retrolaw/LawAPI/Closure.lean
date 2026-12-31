module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Assembly
import OAI.NumberTheory.Langlands.Base.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI.ProvisionClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSplittingAPI.Splitting
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSplit
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.Probability.Langlands.SectionClosure
import OAI.Probability.Langlands.Amal.LawClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Closure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections Arith FundamentalCurve Transverse

attribute [local instance]
  Base.HaveDual.proved
  RichAPI.proved
  ProvisionAPI.proved
  BaseTailsAPI.proved
  BaseStrongOpAPI.proved
  BaseStrongAPI.proved
  TowerCompletionAPI.proved
  ProductLawsAPI.proved
  SecantAPI.proved
  ProductSplittingAPI.proved
  HasWireRealizations.proved
  HasWireExtensions.proved
  RC.FiniteLawAPI.proved

public theorem LawAPI.proved : LawAPI := by
  apply assemble
  · intro B _ _
    have := richBase B
    exact Rich.hasSeed _
  · exact fun T _ => T.full_allSplit
  · exact fun T _ => T.allSplit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

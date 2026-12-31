module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.ExperimentTheorem
import OAI.ArithmeticGeometry.Langlands.Viaduct.Rich
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSplittingAPI.Splitting
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure

/-!
# Experiment theorem closure (Paper 5)
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open CategoryTheory.Langlands NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve Transverse

public theorem MixedKit.proved : MixedKit := by
  exact @mixedKit rankQuotients PNT.primeTheorem
    Arith.HaveCanSpec.proved Arith.EvalRank.proved Arith.EvalSimplex.proved
    LevelSourceAPI.proved TowerAPI.proved haveSC LieQuotientSeparationAPI.proved
    ProductLawsAPI.proved ProductSplittingAPI.proved witnessAPI
    BaseStrongAPI.proved BaseTailsAPI.proved

end OAI.ArithmeticGeometry.Langlands.Viaduct

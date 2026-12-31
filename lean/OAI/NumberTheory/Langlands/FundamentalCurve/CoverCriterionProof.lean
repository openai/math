module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalCover
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverCriterion
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.TransverseWire

/-! Cover criterion -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open ArithmeticIntersections WireSys Transverse

public theorem coverCriterion [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI] :
    CoverCriterionAPI := by
  constructor
  intro B _ _ G _ _ _ _ _ D
  have mass : B.R.wires.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  have := (BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
  have ht : Tails B.R.wires.mass := mass.symm ▸ BaseTailsAPI.tails B
  exact ⟨⟨fun h => h.interval, fun h => h.faithful.isCover ht⟩,
    fun h => h.interval.faithful, fun h => h.isCover ht⟩

end OAI.NumberTheory.Langlands.FundamentalCurve

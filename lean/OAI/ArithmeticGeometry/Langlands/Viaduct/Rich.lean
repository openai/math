module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.ExperimentTheorem
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Screening
import OAI.ArithmeticGeometry.Langlands.Viaduct.BandKit.Absorption
import OAI.NumberTheory.Langlands.Faithful
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Experiment theorem from upstream APIs
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open CategoryTheory.Langlands NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve Transverse WireSys

private theorem baseRich [TowerAPI] [BaseStrongAPI] [BaseTailsAPI]
    (B : Base) [B.Valid] [B.R.NeutralTensor] : BaseRich B := by
  have h : B.R.wires.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  exact {
    high_complete := inferInstance
    high_independent := inferInstance
    low_complete := fun c N => by
      have := c.ci
      exact N.complete
    low_independent := fun _ N => N.independent
    scalar_attained := B.scalar_isLevel.attained
    universal := h.symm ▸ (BaseStrongAPI.strong B).universal
    tails := h.symm ▸ BaseTailsAPI.tails B
  }

private theorem towerRich [TowerAPI] [ProductLawsAPI] [ProductSplittingAPI]
    [HaveSC] [WitnessAPI] [LieQuotientSeparationAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (b : BaseRich B) (T : Tower B) [T.Valid] :
    TowerRich T := by
  have hc : T.D.fiber.IsContinuous :=
    T.complete.continuous.comp _ (continuous_const.prodMk continuous_id)
  refine ⟨HaveSC.sc T, T.complete.attained, T.full_allSplit, hc, ?_⟩
  intro _ E
  refine ⟨?_, ?_, E.continuous, fun ω _ x => E.align ω x⟩
  · have := b.universal.hasTransverse B.R.wires rfl
    have : T.D.fiber.sub.sys.Complete := T.complete.complete
    obtain ⟨X, hX, q, -, h⟩ :=
      WitnessAPI.regular (S := T.D.fiber.sub.sys) b.tails _ hc T.faithful
    exact ⟨X, q, hX.symm ▸ one_pos, fun k _ _ => h k _⟩
  · intro k X x
    have h : (T.D.fiber.fix Set.univ).mem (B.D.sub.incl x) :=
      T.quotient_scalar.fix_fiber.symm ▸ B.D.sub.incl_mem x
    apply T.D.fiber.sub.incl.injective
    rw [← T.D.fiber.eval_incl]
    exact (T.D.fiber.mem_fix.mp h).2 k trivial

theorem mixedKit [RankQuotients.{0}] [PNT.PrimeTheorem]
    [Arith.HaveCanSpec] [Arith.EvalRank] [Arith.EvalSimplex]
    [LevelSourceAPI] [TowerAPI] [HaveSC] [LieQuotientSeparationAPI]
    [ProductLawsAPI] [ProductSplittingAPI] [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI] :
    MixedKit := by
  have := BandKit.from_PNT
  exact {
    tensor := fun _ => inferInstance
    base := baseRich
    tower := fun T => towerRich (baseRich _) T
    negative := fun B _ U => Negative.inhabited B U
    exhibit := fun T _ c N F => exhibit T c N F
  }

/-- Also used in the opposite-window reading of the experiment. -/
theorem canSpec_good [Arith.HaveCanSpec] (B : Base) [B.Valid] (v : B.R.Place) :
    v.canSpec.Good :=
  inferInstance

end OAI.ArithmeticGeometry.Langlands.Viaduct

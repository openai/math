module

public import OAI.NumberTheory.Langlands.Base.MomentProof
public import OAI.NumberTheory.Langlands.Base.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Explicit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toll
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith Mixed FundamentalCurve _root_.MeasureTheory

public theorem collect
    [HaveCanSpec] [HaveTiltTrick] [HaveGroupingKit]
    [HaveSpindle] [HaveDual] [DualSpindleAPI] [Tape.Label.ArtinAPI]
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}] [Jet.SetupAPI] [SlotsAPI]
    [Price.AggregateTheory] [ArtinComparison] [ContactTheory] [ArtinLevelAPI]
    [DescentAPI] [BaseDescentAPI]
    (B : Base) [B.Valid] [B.R.TotalOnKit] [B.R.SlopeTensor] [B.R.PrefixKit] :
    B.Prelim ∧ (B.Rigidity → B.MomentLaw) := by
  have level := ArtinLevelAPI.level B
  have inp (F : GField) : B.ArtinDepthInput F := by
    refine ⟨ContactTheory.contactLaw (level F), ?_, leg_spindle⟩
    have v : (B.artin F).Voice := ⟨_, (level F).exists_witness⟩
    apply v.waveLaw.lambda
    apply MatchesFrob.of_cofinite
    refine Filter.Eventually.of_forall fun p _ => ?_
    rw [PrimeMotion.law_eq_map _ _ ((level F).measurable_h p).aemeasurable,
      ae_map_iff ((level F).measurable_h p).aemeasurable
      ((Set.toFinite _).measurableSet)]
    exact Filter.Eventually.of_forall fun e => ⟨_,p_sector B p e F,rfl⟩
  have a : Moment.Ante B := by
    refine ⟨inp, level, ?_⟩
    intro F E h
    refine ⟨.map _, ?_⟩
    filter_upwards [(level F).retained_mem] with p hp e
    exact Prod.ext rfl (ArtinLevelAPI.res B h hp e)
  have d := BaseDescentAPI.scope B
  let := DescentAPI.scales d
  let := (DescentAPI.forms d).lines B.infinity
  have p := a.prelim (inp _).anchored
  exact ⟨p, fun r => (a.finale p r).momentLaw⟩

end OAI.NumberTheory.Langlands.Base

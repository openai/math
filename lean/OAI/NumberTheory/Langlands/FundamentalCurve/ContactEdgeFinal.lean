module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLocalLaws.HaveLocal
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses
public import OAI.NumberTheory.Langlands.GField.Qi
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Inputs
import OAI.NumberTheory.Langlands.MarginalCalc
import OAI.NumberTheory.Langlands.TimeGroup.Central
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-!
# Contact laws on a straight Lie level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LocalLaw TimeGroup GField Set _root_.MeasureTheory

namespace Contact

open Langlands

/-- Local laws and inputs for applying the intermediate statements of §22. -/
structure LocalResult (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (containsQi : Prop) : Prop where
  finite : 0 < period D → FiniteLaw D
  real : period D = 0 → RealBound D
  finiteHyp : 0 < period D → FiniteHyp D
  realHyp : period D = 0 → containsQi → RealHyp D
  central : ∃ a : D, a ∈ Subgroup.center D ∧ 0 < time a

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [ArtinContact K]
  (x : PlacePt K)

-- As in plus_part; kept separate to avoid changing transitive dependencies.
private lemma plus (hz : x.rational.period = 0) :
    ((x.contact.restrict {z | GalCompact.artin K qi z.2 = 1}).map
        (fun z => z.1.toAdd)).restrict (Ioi 0) = plusMarginal := by
  rw [← x.restrict_rational qi.base] at hz
  cases h : x.place qi.base with
  | finite v =>
    rw [h, Place.restrict_finite] at hz
    exact ((Place.finite_period_pos _).ne' hz).elim
  | infinite v =>
    obtain ⟨c,hd,hx⟩ := ArtinContact.arch x qi v h
    have hc : c ≠ 1 := fun he => one_notMem_conjugations le_rfl ⟨_,he ▸ hd⟩
    let π := GalCompact.artin K qi
    refine (x.restricted_marginalOn π (measurableSet_singleton 1)).trans ?_
    ext s hs
    have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
    have hm := (continuous_fst.toAdd.measurable hs').inter
      (measurable_snd (measurableSet_singleton (1:qi.G)))
    rw [hx, Measure.restrict_apply hs, Measure.map_apply continuous_fst.toAdd.measurable hs',
      Measure.restrict_apply (continuous_fst.toAdd.measurable hs'),
      archLambda, Measure.add_apply, Measure.map_apply (by fun_prop) hm,
      Measure.map_apply (by fun_prop) hm]
    change plusMeasure ((s ∩ Ioi 0) ∩ {t | (1:qi.G) = 1}) +
      minusMeasure ((s ∩ Ioi 0) ∩ {t | c = 1}) = _
    simp only [hc, ofPred_false, ofPred_true, inter_univ, inter_empty, measure_empty, add_zero]
    rw [plusMeasure, withDensity_apply _ hs', plusMarginal, withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    apply setLIntegral_congr_fun hs'
    intro t ht
    dsimp [plusDensity]
    rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.2)))]

lemma projected_result [LocalLaws K] [ContactMarginal K]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (q : K →ₜ* G) (hq : Function.Surjective q) :
    letI := x.setupOn q
    LocalResult (x.DOn q) (∀ k, q k = 1 → GalCompact.artin K qi k = 1) := by
  let := x.setupOn q
  refine ⟨fun h => LocalLaws.finite x h q, fun h => LocalLaws.realOn x h q,
    finiteHyp x q, ?_, ?_⟩
  · intro hz he
    let π := GalCompact.artin K qi
    exact realHyp x q hz
      ⟨π.toMonoidHom.ker,(isOpen_discrete {1}).preimage π.continuous⟩ (plus x hz) hq he
  · rcases (x.hasPeriod_DOn q).nonneg.lt_or_eq with h|h
    · exact (finiteHyp x q h).central
    have e := (x.hasPeriod_DOn q).range_tau; rw [← h, grid_zero] at e
    obtain ⟨a,ha⟩ := range_eq_univ.mp e 1
    exact exists_center_pos _ ⟨a,ha.symm ▸ zero_lt_one⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

private theorem move {D D' : ClosedSubgroup (TimeGroup G)}
    {μ μ' : Measure (TimeGroup G)} (h : GoodContact D μ) (h' : GoodContact D' μ') (e : μ = μ')
    {p p' : ℝ} (hp : HasPeriod D p) (hp' : HasPeriod D' p') (he : p = p') {P : Prop} :
    (letI := h'.setup hp'; LocalResult D' P) → letI := h.setup hp; LocalResult D P := by
  subst μ' p'
  obtain rfl : D = D' := by
    ext z
    rcases eq_or_ne z 1 with rfl|hne
    · simp
    exact (h.support hne).symm.trans (h'.support hne)
  exact id

end Contact

namespace Tower.Level

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}

def ContainsQi (L : T.Level) : Prop := ∀ k, L.proj k = 1 → GalCompact.artin T.K qi k = 1

variable [HaveLocalLaws] (x : L.CompactPt)

@[implicit_reducible] def CompactPt.localSetup : Setup (stab L.K x) :=
  x.good_contact.setup x.hasPeriod_stab

/-- The two laws (§22.1), and the supplementary inputs for the state theorems. -/
theorem CompactPt.localResult [IsCompactLie L.K] :
    letI := x.localSetup; Contact.LocalResult (stab L.K x) L.ContainsQi := by
  let y := ((full : T.Level).compactPt x.label x.eval).asPlacePt
  have hc := L.contact_eq_contactOn x.label x.eval
  rw [x.compactPt_eval] at hc
  apply Contact.move x.good_contact (y.good_contactOn L.proj) hc x.hasPeriod_stab
    (y.hasPeriod_DOn L.proj) _ (Contact.projected_result y L.proj L.proj_surjective)
  rw [PlacePt.rational_eq_label]
  dsimp only [y]
  rw [PlacePt.asCompactPt, CompactPt.asPlacePt, label_compactPt]

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve

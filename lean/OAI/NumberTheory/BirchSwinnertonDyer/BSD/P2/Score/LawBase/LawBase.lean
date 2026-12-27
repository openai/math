module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Score laws: existence

We follow the two-chain construction by intersection lengths. For
constructing the measure realizing all the rectangles at once, we
implement this using density:

* restriction below each cut gives a score, hence a one-dimensional
  measure;
* this measure varies monotonically with the cut;
* its density against the full measure gives conditional mass on an
  auxiliary unit interval.

Only countably many densities at a time need be compared. As usual
no disintegration of an ultralimit is required.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory Filter Topology

namespace BSD.P2.Score.LawBase
open SharedCat

theorem ext_real_Ici {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, μ.real (Ici a) = ν.real (Ici a)) : μ = ν :=
  Measure.ext_of_Ici μ ν fun a =>
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a)

private lemma extend_column {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (s : Set Ω)
    (h : ∀ a, μ (f ⁻¹' Ici a ∩ s) = ν (f ⁻¹' Ici a ∩ s)) {t} (ht : MeasurableSet t) :
    μ (f ⁻¹' t ∩ s) = ν (f ⁻¹' t ∩ s) := by
  have key (w : Measure Ω) {r : Set ℝ} (hr : MeasurableSet r) :
      (w.restrict s).map f r = w (f ⁻¹' r ∩ s) := by
    rw [Measure.map_apply hf hr, Measure.restrict_apply (hf hr)]
  have he : (μ.restrict s).map f = (ν.restrict s).map f :=
    Measure.ext_of_Ici _ _ fun a => by
      rw [key _ measurableSet_Ici, key _ measurableSet_Ici]
      exact h a
  rw [← key μ ht, ← key ν ht, he]

theorem ext_real_rect {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  apply Measure.ext_prod
  intro s t hs ht
  change μ (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) = ν (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t)
  rw [inter_comm]
  refine extend_column measurable_snd _ (fun b => ?_) ht
  rw [inter_comm]
  refine extend_column measurable_fst _ (fun a => ?_) hs
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a b)

section Tail

private lemma realize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℝ → Set Ω) (hs : ∀ a, MeasurableSet (s a))
    (ha : ∀ a b, a < b → s b ≤ᵐ[μ] s a)
    (hL : ∀ a, Tendsto (fun b => μ.real (s b)) (𝓝[<] a) (𝓝 (μ.real (s a))))
    (hT : Tendsto (fun b => μ.real (s b)) atTop (𝓝 0))
    (hB : Tendsto (fun b => μ.real (s b)) atBot (𝓝 (μ.real univ))) :
    ∃ p : Ω → ℝ, Measurable p ∧ ∀ a, p ⁻¹' Ici a =ᵐ[μ] s a := by
  classical
  let X (w : Ω) := ⨆ q : ℚ, if w ∈ s q then ((q : ℝ) : EReal) else ⊥
  have hX : Measurable X :=
    Measurable.iSup fun _ => .ite (hs _) measurable_const measurable_const

  have key (a : ℝ) : {w | (a:EReal) ≤ X w} =ᵐ[μ] s a := by
    refine (ae_eq_of_ae_subset_of_measure_ge ?_ ?_ (hs a).nullMeasurableSet
      (measure_ne_top _ _)).symm
    · have low (q : ℚ) : ∀ᵐ w ∂μ, (q:ℝ) < a → w ∈ s a → ((q:ℝ):EReal) ≤ X w := by
        by_cases hq : (q:ℝ) < a
        · filter_upwards [ha _ _ hq] with w hw _ hw'
          exact le_iSup_of_le q (_root_.ite_eq_left (hw hw')).ge
        · exact Eventually.of_forall fun _ h => (hq h).elim
      filter_upwards [ae_all_iff.mpr low] with w hw hw'
      by_contra! hn
      obtain ⟨b,hb,hba⟩ := EReal.exists_between_coe_real hn
      obtain ⟨q,hq,hqa⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hba)
      exact (hb.trans (EReal.coe_lt_coe_iff.mpr hq)).not_ge (hw q hqa hw')
    · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
      apply ge_of_tendsto (hL a)
      filter_upwards [self_mem_nhdsWithin] with b hb
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae

      have high (q : ℚ) : ∀ᵐ w ∂μ, b < (q:ℝ) → w ∈ s q → w ∈ s b := by
        by_cases hq : b < (q:ℝ)
        · filter_upwards [ha _ _ hq] with w hw _ using hw
        · exact Eventually.of_forall fun _ h => (hq h).elim
      filter_upwards [ae_all_iff.mpr high] with w hw hw'
      obtain ⟨q,hq⟩ := lt_iSup_iff.mp (show (b:EReal) < X w from
        (EReal.coe_lt_coe_iff.mpr hb).trans_le hw')
      split at hq
      · exact hw q (EReal.coe_lt_coe_iff.mp hq) ‹_›
      · exact (not_lt_bot hq).elim
  have hmass (a : ℝ) : μ.real {w | (a:EReal) ≤ X w} = μ.real (s a) :=
    congrArg ENNReal.toReal (measure_congr (key a))

  have top : ∀ᵐ w ∂μ, X w ≠ ⊤ := by
    rw [ae_iff]
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (ge_of_tendsto' hT fun a => ?_) measureReal_nonneg)
    rw [← hmass]
    exact measureReal_mono fun w hw => le_top.trans_eq (not_ne_iff.mp hw).symm
  have bot : ∀ᵐ w ∂μ, X w ≠ ⊥ := by
    rw [ae_iff]
    have ht := tendsto_const_nhds (x := μ.real univ) |>.sub hB
    rw [sub_self] at ht
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (ge_of_tendsto' ht fun a => ?_) measureReal_nonneg)
    rw [← hmass, ← measureReal_compl (measurableSet_le measurable_const hX)]
    exact measureReal_mono fun w hw h => (EReal.bot_lt_coe a).not_ge
      (le_of_le_of_eq h (not_ne_iff.mp hw))
  refine ⟨_, hX.ereal_toReal, fun a => EventuallyEq.trans ?_ (key a)⟩
  filter_upwards [top,bot] with w ht hb
  change (a ≤ (X w).toReal) = _
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal ht hb]

end Tail

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (f g : Score L)

private lemma realize_score {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℝ → Set Ω) (hs : ∀ a, MeasurableSet (s a))
    (ha : ∀ a b, a < b → s b ≤ᵐ[μ] s a)
    (hm : ∀ a, μ.real (s a) = size (f.level a))
    (hu : μ.real univ = size (⊤ : L)) :
    ∃ p : Ω → ℝ, Measurable p ∧ ∀ a, p ⁻¹' Ici a =ᵐ[μ] s a := by
  refine realize μ s hs ha ?_ ?_ ?_
  · simp_rw [hm]
    exact fun a => (continuous_size.tendsto _).comp (f.tendsto_level_left a)
  · simp_rw [hm]
    rw [← size_bot (X := L)]
    exact (continuous_size.tendsto _).comp f.tendsto_level_atTop
  · simp_rw [hm, hu]
    exact (continuous_size.tendsto _).comp f.tendsto_level_atBot

private lemma law_aux :
    (∀ a, f.law.real (Ici a) = size (f.level a)) ∧ f.law.real univ = size (⊤ : L) := by
  let μ := volume.restrict (Ioc 0 (size (⊤ : L)))
  have hu : μ.real univ = size (⊤ : L) := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, Real.volume_real_Ioc,
      sub_zero, max_eq_left (size_nonneg _)]

  let s a := Ioc 0 (size (f.level a))
  have hm (a : ℝ) : μ.real (s a) = size (f.level a) := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr
      (Ioc_subset_Ioc_right (size_mono le_top)), ← measureReal_def, Real.volume_real_Ioc,
      sub_zero, max_eq_left (size_nonneg _)]
  obtain ⟨p,hp,ht⟩ := realize_score f μ s (fun _ => measurableSet_Ioc)
    (fun a b h => Eventually.of_forall fun _ hx =>
      Ioc_subset_Ioc_right (size_mono (f.antitone h.le)) hx) hm hu
  have hp' (a : ℝ) : (μ.map p).real (Ici a) = size (f.level a) := by
    rw [measureReal_def, Measure.map_apply hp measurableSet_Ici, measure_congr (ht a)]
    exact hm a
  have h := law_spec_of_exists f ⟨_,inferInstance,hp'⟩
  refine ⟨h,?_⟩
  have he : f.law = μ.map p :=
    ext_real_Ici fun a => (h a).trans (hp' a).symm
  rw [he, measureReal_def, Measure.map_apply hp MeasurableSet.univ]
  exact hu

theorem law_Ici (a : ℝ) : f.law.real (Ici a) = size (f.level a) :=
  (law_aux f).1 a

private lemma mono {a b : L} (hab : a ≤ b) :
    (g.restrict a).law ≤ (g.restrict b).law := by
  have : Fact (a ≤ b) := ⟨hab⟩
  have he : (g.grade a b).law + (g.restrict a).law = (g.restrict b).law := by
    refine ext_real_Ici fun t => ?_
    rw [measureReal_add_apply, law_Ici, law_Ici, law_Ici, size_Icc, size_Iic, size_Iic,
      level_grade, level_restrict, level_restrict, coe_gradeMap, coe_restrictMap, coe_restrictMap]
    have h := size_inf_add_size_sup (g.level t ⊓ b) a
    rw [inf_assoc, inf_eq_right.mpr hab] at h
    linarith only [h]
  rw [← he]
  intro s; rw [Measure.add_apply]; exact le_add_self

section Density

private def unit : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsProbabilityMeasure unit :=
  ⟨by rw [unit, Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

private def event (μ ν : Measure ℝ) : Set (ℝ × ℝ) :=
  {x | x.2 ≤ (min (ν.rnDeriv μ x.1) 1).toReal}

private lemma event_meas (μ ν : Measure ℝ) : MeasurableSet (event μ ν) :=
  measurableSet_le measurable_snd
    ((((Measure.measurable_rnDeriv _ _).comp measurable_fst).min measurable_const).ennreal_toReal)

variable {μ ν η : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]

private lemma event_mono (h : ν ≤ η) (he : η ≤ μ) :
    event μ ν ≤ᵐ[μ.prod unit] event μ η := by
  have hr : ν.rnDeriv μ ≤ᵐ[μ] η.rnDeriv μ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (fun s _ _ => ?_)
    rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans he)),
      Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le he)]
    exact h _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with x hx
  exact fun hx' => le_trans hx' (ENNReal.toReal_mono ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne
    (min_le_min_right _ hx))

private lemma event_rect (h : ν ≤ μ) {s : Set ℝ} (hs : MeasurableSet s) :
    (μ.prod unit).real (event μ ν ∩ Prod.fst ⁻¹' s) = ν.real s := by
  unfold Measure.real
  congr 1
  rw [Measure.prod_apply ((event_meas μ ν).inter (measurable_fst hs)),
      ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h), ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  change ν.rnDeriv μ x ≤ 1 at hx
  by_cases hx' : x ∈ s
  · rw [indicator_of_mem hx']
    have he : Prod.mk x ⁻¹' (event μ ν ∩ Prod.fst ⁻¹' s) = Iic (ν.rnDeriv μ x).toReal := by
      ext
      simp [event, hx', min_eq_left hx]
    have hlo : (ν.rnDeriv μ x).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hx
    have hi : Iic (ν.rnDeriv μ x).toReal ∩ Ioc 0 1 = Ioc 0 (ν.rnDeriv μ x).toReal :=
      Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hlo⟩⟩
    rw [he, unit, Measure.restrict_apply measurableSet_Iic, hi,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne]
  · rw [indicator_of_notMem hx']
    have he : Prod.mk x ⁻¹' (event μ ν ∩ Prod.fst ⁻¹' s) = ∅ := by ext; simp [hx']
    rw [he, measure_empty]

end Density

theorem pair_rect (a b) :
    (f.pair g).real (Ici a ×ˢ Ici b) = size (f.level a ⊓ g.level b) := by
  let μ := (g.restrict ⊤).law
  let ν (t : ℝ) := (g.restrict (f.level t)).law
  have hle (t) : ν t ≤ μ := mono g le_top
  have hm (t) : (μ.prod unit).real (event μ (ν t)) = size (f.level t) := by
    have h := event_rect (hle t) MeasurableSet.univ
    rw [preimage_univ, inter_univ] at h
    exact h.trans (law_aux _).2
  have hu : (μ.prod unit).real univ = size (⊤ : L) := by
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := unit), mul_one]
    exact (law_aux _).2
  obtain ⟨p,hp,ht⟩ := realize_score f (μ.prod unit) _ (fun t => event_meas μ (ν t))
    (fun _ _ h => event_mono (mono g (f.antitone h.le)) (hle _)) hm hu
  refine pair_spec_of_exists f g ⟨(μ.prod unit).map (fun w => (p w, w.1)),
    inferInstance, fun t u => ?_⟩ a b
  rw [measureReal_def, Measure.map_apply (hp.prodMk measurable_fst)
    (measurableSet_Ici.prod measurableSet_Ici)]
  change ((μ.prod unit) (p ⁻¹' Ici t ∩ Prod.fst ⁻¹' Ici u)).toReal = _
  rw [measure_congr ((ht t).inter (.refl _ _)), ← measureReal_def,
    event_rect (hle t) measurableSet_Ici]
  rw [inf_comm]
  exact law_Ici _ _

end BSD.P2.Score.LawBase

end OAI.NumberTheory.BirchSwinnertonDyer

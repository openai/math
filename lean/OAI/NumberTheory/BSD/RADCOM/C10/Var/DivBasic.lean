module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Div
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# DivBound basic properties
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.DivBound
open Set Topology Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω s : Set E} {F G : E → E} {c d φ : E → ℝ}

lemma pair_out {x : E} (hx : x ∉ tsupport φ) : pairing φ F c x = 0 := by
  simp [pairing, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

lemma Test.subset (h : Test Ω φ) : tsupport φ ⊆ Ω :=
  h.loc.trans interior_subset

lemma Test.integrable (h : Test Ω φ) (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] :
    Integrable (pairing φ F c) μ := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (.of_support_subset_isCompact h.compact (fun x hx => by_contradiction fun hx' => hx (pair_out hx')))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · have hΩ := mem_interior_iff_mem_nhds.mp (h.loc hx)
    exact (((h.smooth.continuous_fderiv one_ne_zero).continuousAt.clm_apply
      (hF.continuousAt hΩ)).add (h.smooth.continuous.continuousAt.mul (hc.continuousAt hΩ)))
  · refine continuousAt_const (y := (0:ℝ)) |>.congr ?_
    exact ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx).mono
      fun y hy => (pair_out hy).symm

lemma restrict (h : DivBound Ω F c) (hs : s ⊆ Ω) : DivBound s F c := by
  refine ⟨h.continuousOn.mono hs, h.cost.mono hs, ?_⟩
  intro φ hφ _ _ μ _
  exact h.weak { hφ with loc := hφ.loc.trans (interior_mono hs) } μ

lemma change (h : DivBound Ω F c) (hd : ContinuousOn d Ω) (hG : EqOn F G Ω)
    (hle : ∀ x ∈ Ω, c x ≤ d x) : DivBound Ω G d := by
  have hG' : ContinuousOn G Ω := h.continuousOn.congr hG.symm
  refine ⟨hG', hd, ?_⟩
  intro φ hφ _ _ μ _
  refine (h.weak hφ μ).trans (integral_mono (hφ.integrable h.continuousOn h.cost)
    (hφ.integrable hG' hd) fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · replace hx := hφ.subset hx
    simp only [pairing, hG hx, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (hle x hx) (hφ.nonneg x)
  rw [pair_out hx, pair_out hx]

lemma congr (h : DivBound Ω F c) (hG : EqOn F G Ω) (hd : EqOn c d Ω) :
    DivBound Ω G d :=
  h.change (h.cost.congr hd.symm) hG (fun _ hx => (hd hx).le)

lemma mono (h : DivBound Ω F c) (hd : ContinuousOn d Ω) (hle : ∀ x ∈ Ω, c x ≤ d x) :
    DivBound Ω F d :=
  h.change hd (fun _ _ => rfl) hle

lemma zero : DivBound Ω (fun _ => 0) (fun _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, by intros; simp [pairing]⟩

lemma add (h : DivBound Ω F c) (k : DivBound Ω G d) :
    DivBound Ω (fun x => F x + G x) (fun x => c x + d x) := by
  refine ⟨h.continuousOn.add k.continuousOn, h.cost.add k.cost, ?_⟩
  intro φ hφ _ _ μ _
  have hh := add_nonneg (h.weak hφ μ) (k.weak hφ μ)
  rw [← integral_add (hφ.integrable h.continuousOn h.cost)
      (hφ.integrable k.continuousOn k.cost)] at hh
  simpa only [pairing, map_add, mul_add, add_assoc, add_comm, add_left_comm] using hh

lemma sum {ι : Type*} {s : Finset ι} {F : ι → E → E} {c : ι → E → ℝ}
    (h : ∀ i ∈ s, DivBound Ω (F i) (c i)) :
    DivBound Ω (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, c i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma smul (h : DivBound Ω F c) {a : ℝ} (ha : 0 ≤ a) :
    DivBound Ω (fun x => a • F x) (fun x => a * c x) := by
  refine ⟨continuousOn_const.smul h.continuousOn, continuousOn_const.mul h.cost, ?_⟩
  intro φ hφ _ _ μ _
  have hh := mul_nonneg ha (h.weak hφ μ)
  rw [← integral_const_mul] at hh
  simpa only [pairing, map_smul, smul_eq_mul, mul_add, mul_left_comm] using hh

variable {ι : Type*} {l : Filter ι}

section
variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
  {f : X → Y} {g : ι → X → Y} {s : Set X}

lemma continuousOn_of_joint [l.NeBot]
    (h : ∀ x ∈ s, Tendsto (fun p => g p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x))) :
    ContinuousOn f s := by
  have ht x (hx : x ∈ s) : Tendsto (fun i => g i x) l (𝓝 (f x)) :=
    (h x hx).comp (tendsto_id.prodMk <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_const_nhds (Eventually.of_forall fun _ => hx))
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hj : Tendsto (fun p => g p.2 p.1) (𝓝[s] x ×ˢ l) (𝓝 (f x)) :=
    (h x hx).comp (tendsto_snd.prodMk tendsto_fst)
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hj _ (half_pos hε)).curry]
    with y hy hy'
  exact lt_of_le_of_lt
    (le_of_tendsto ((ht y hy).dist tendsto_const_nhds) (hy'.mono fun i hi => hi.le))
    (half_lt_self hε)

lemma joint_of_locallyUniform (hf : ContinuousOn f s)
    (h : TendstoLocallyUniformlyOn g f l s) (x : X) (hx : x ∈ s) :
    Tendsto (fun p => g p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) := by
  exact ((hf x hx).tendsto.comp tendsto_snd).congr_dist
    (tendsto_uniformity_iff_dist_tendsto_zero.mp
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h x hx))

lemma locallyUniform_of_joint [l.NeBot]
    (h : ∀ x ∈ s, Tendsto (fun p => g p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn g f l s := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx =>
    tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_
  simpa only [dist_self, Function.comp_apply] using
    (((continuousOn_of_joint h x hx).tendsto.comp tendsto_snd).dist (h x hx))

end

/-- Limit stability in a joint (continuous) convergence format. -/
lemma of_tendsto [l.NeBot] {A : ι → E → E} {b : ι → E → ℝ}
    (h : ∀ᶠ i in l, DivBound Ω (A i) (b i))
    (hF : ∀ x ∈ Ω, Tendsto (fun p => A p.1 p.2) (l ×ˢ 𝓝[Ω] x) (𝓝 (F x)))
    (hc : ∀ x ∈ Ω, Tendsto (fun p => b p.1 p.2) (l ×ˢ 𝓝[Ω] x) (𝓝 (c x))) :
    DivBound Ω F c := by
  have hF' := continuousOn_of_joint hF
  have hc' := continuousOn_of_joint hc
  refine ⟨hF', hc', ?_⟩
  intro φ hφ _ _ μ _
  have hu : TendstoUniformlyOn (fun i => pairing φ (A i) (b i))
      (pairing φ F c) l (tsupport φ) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hφ.compact).mp
    refine TendstoLocallyUniformlyOn.mono (locallyUniform_of_joint fun x hx => ?_) hφ.subset
    have ts : Tendsto Prod.snd (l ×ˢ 𝓝[Ω] x) (𝓝 x) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have ha : Continuous (fun p : E × E => fderiv ℝ φ p.1 p.2) :=
      ((hφ.smooth.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    exact ((ha.tendsto _).comp (ts.prodMk_nhds (hF x hx))).add
      (((hφ.smooth.continuous.tendsto x).comp ts).mul (hc x hx))
  let I := ∫ x, pairing φ F c x ∂μ
  have he (ε : ℝ) (hε : 0 < ε) : -(ε * μ.real (tsupport φ)) ≤ I := by
    obtain ⟨i, hi, hdist⟩ := (h.and (Metric.tendstoUniformlyOn_iff.mp hu ε hε)).exists
    have hl : ‖I - ∫ x, pairing φ (A i) (b i) x ∂μ‖ ≤ ε * μ.real (tsupport φ) := by
      unfold I
      rw [← integral_sub (hφ.integrable hF' hc') (hφ.integrable hi.continuousOn hi.cost),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := tsupport φ) (by intro x hx; rw [pair_out hx, pair_out hx, sub_self])]
      exact norm_setIntegral_le_of_norm_le_const
        (IsCompact.measure_lt_top hφ.compact)
        (fun x hx => by rw [← dist_eq_norm]; exact (hdist x hx).le)
    rw [Real.norm_eq_abs] at hl
    exact (abs_le.mp hl).1.trans (sub_le_self _ (hi.weak hφ μ))
  have hl : Tendsto (fun ε : ℝ => -(ε * μ.real (tsupport φ))) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hz.mul_const (μ.real (tsupport φ))).neg
  exact le_of_tendsto hl (eventually_mem_nhdsWithin.mono he)

lemma of_locallyUniform [l.NeBot] {A : ι → E → E} {b : ι → E → ℝ}
    (h : ∀ᶠ i in l, DivBound Ω (A i) (b i))
    (hF : TendstoLocallyUniformlyOn A F l Ω)
    (hc : TendstoLocallyUniformlyOn b c l Ω) : DivBound Ω F c :=
  of_tendsto h
    (joint_of_locallyUniform (hF.continuousOn
      (h.mono fun _ hi => hi.continuousOn).frequently) hF)
    (joint_of_locallyUniform (hc.continuousOn
      (h.mono fun _ hi => hi.cost).frequently) hc)

end OAI.NumberTheory.BSD.RADCOM.DivBound

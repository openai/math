module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ShortTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveChar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveExt
import OAI.NumberTheory.Langlands.ShortGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.GroupTheory.Langlands.FejerExist
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Shrinking-time correlations against the wave

Paper 1, `wave:gap`. A bridge recording this intermediate formula *after*
the construction of the wave; via short-test resolvent as there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveIntro

open GroupTheory.Langlands LieTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}
  {B : ℝ → ℝ}

omit [MeasurableSpace G] [BorelSpace G] in
lemma test_trig {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {v : C(G, ℂ)} (hv : v ∈ trig G) :
    IsGroupTest (fun z : TimeGroup G => f z.1.toAdd * v z.2) := by
  have hs : Smooth (⇑v) := by
    intro g
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨X, i, j, rfl⟩ := h
      exact (X.contDiff_coeff i j g).of_le le_top
    | zero => exact contDiff_const
    | add _ _ _ _ hf hg => exact hf.add hg
    | smul _ _ _ hf => exact contDiff_const.smul hf
  exact (TimeGroup.isGroupTest_time hf hk).mul_right
    (hs.comp_hom (ContinuousMonoidHom.snd (Multiplicative ℝ) G))

private lemma corr_smooth (hd : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    ContDiff ℝ ∞ (fun x => (shortCorr B x : ℂ)) := by
  let g (x) := B (-x)
  have hg : LocallyIntegrable g volume :=
    (hd.continuous.comp continuous_neg).locallyIntegrable
  let m := ContinuousLinearMap.mul ℝ ℝ
  have : shortCorr B = fun x => convolution B g m volume (-x) := by
    ext x
    change (∫ y, B y * B (y + x)) = ∫ y, B y * B (-(-x - y))
    simp
  rw [this]
  exact Complex.ofRealCLM.contDiff.comp
    ((hk.contDiff_convolution_left m hd hg).comp contDiff_neg)

private def D (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (B : ℝ → ℝ) (ρ : UDual G) :=
  shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B

omit [IsCompactLie G] [BorelSpace G] in
private lemma corr_char (hw : IsLieWave S h W) (hb : ShortTest B) (hd : ContDiff ℝ ∞ B)
    (ρ : UDual G) :
    W.L (fun z => shortCorr B z.1.toAdd * ρ.char z.2) = ρ.dim * -(D S h B ρ : ℂ) := by
  rw [hw.char ρ (corr_smooth hd hb.compact) hb.corr_compactC, modeWave, hb.pole_corr,
    hb.angFT_corr, integral_complex_ofReal, D, shortCoeff_eq, shortCost]
  have he : (poleCoeff ρ : ℂ) * ρ.dim = (poleCoeff ρ : ℂ) := by
    exact_mod_cast poleCoeff_mul_dim ρ
  push_cast
  linear_combination -(shortPole B : ℂ) * he

/-- Exact finite-mode evaluation; coefficient equals identity-value of projection times -D. -/
private lemma corr_trig (hw : IsLieWave S h W) (hb : ShortTest B) (hd : ContDiff ℝ ∞ B)
    {v : C(G, ℂ)} (hv : v ∈ trig G) {s : Finset (UDual G)}
    (hs : ∀ ρ ∉ s, ρ.fourier v = 0) :
    W.L (fun z => shortCorr B z.1.toAdd * v z.2) =
      ∑ ρ ∈ s, ρ.proj v 1 * -(D S h B ρ : ℂ) := by
  let f (x) := (shortCorr B x : ℂ)
  have hd' := corr_smooth hd hb.compact
  have hk := hb.corr_compactC
  let F (z : TimeGroup G) := f z.1.toAdd * v z.2
  have hc (ρ : UDual G) :
      W.L (fun z => Wave.coeff ρ F z.1.toAdd * ρ.char z.2) =
        ρ.proj v 1 * -(D S h B ρ : ℂ) := by
    let c := ∫ g, v g * ρ.char g⁻¹ ∂haarProb G
    have e : (fun z : TimeGroup G => Wave.coeff ρ F z.1.toAdd * ρ.char z.2) =
        c • (fun z : TimeGroup G => f z.1.toAdd * ρ.char z.2) := by
      ext z : 1
      simp only [Wave.coeff, F, mul_assoc, integral_const_mul, Pi.smul_apply, smul_eq_mul]
      dsimp [c]
      ring
    rw [e, hw.smul _ (Wave.test_char ρ.urep hd' hk), corr_char hw hb hd ρ,
      ρ.proj_apply (integrable_haarProb_continuous v.continuous)]
    simp only [mul_one, c]; ring
  obtain ⟨k, hk'⟩ := exists_fejerApprox (G := G)
  have he := Wave.expansion (f := F) hw.toIsCentralDistribution hk' (test_trig hd' hk hv)
  simp_rw [hc] at he
  apply tendsto_nhds_unique he
  let r ρ := (ρ : UDual G).proj v 1 * -(D S h B ρ : ℂ)
  have : Tendsto (fun n => ∑ ρ ∈ s, ((k n).weight ρ : ℂ) * r ρ)
      atTop (𝓝 (∑ ρ ∈ s, r ρ)) := by
    apply tendsto_finsetSum
    intro ρ _
    simpa using ((hk'.tendsto_weight ρ).ofReal.mul_const (r ρ))
  refine this.congr fun n => ?_
  classical
  symm
  refine (Finset.sum_subset Finset.subset_union_left ?_).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := (k n).indices) (s₂ := s)) ?_).symm
  · intro ρ _ hρ
    rw [(k n).weight_off hρ, Complex.ofReal_zero, zero_mul]
  · intro ρ _ hρ
    simp [ρ.proj_eq_zero.mpr (hs ρ hρ)]

open scoped Analysis.Langlands.Frobenius in
private lemma int_trig {μ : Measure G} [IsFiniteMeasure μ] (hμ : IsCentralMeasure μ)
    {v : C(G, ℂ)} {s : Finset (UDual G)}
    (hs : ∀ ρ ∉ s, ρ.fourier v = 0) :
    (∫ g, v g ∂μ) = ∑ ρ ∈ s, ρ.proj v 1 * charMoment μ ρ := by
  conv_lhs => rw [← sum_proj_eq_of_fourier hs]
  simp only [ContinuousMap.sum_apply]
  rw [integral_finsetSum _ fun ρ _ =>
    (ρ.proj v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [UDual.proj, ρ.integral_poly, hμ.integral_ρ, ρ.poly_apply, map_one,
    mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ring

private lemma tendsto_coeff (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (d e : ℝ) :
    Tendsto (fun n => (a n : ℂ) * ↑((a n + d) / (a n + e)) - ((a n : ℂ) + d))
      atTop (𝓝 (-(e : ℂ))) := by
  have h := (((ha.atTop_add tendsto_const_nhds (C := e)).const_div_atTop (d - e)).const_add 1).mul_const (-e)
  simp only [add_zero, one_mul] at h
  have hl := h.ofReal
  rw [Complex.ofReal_neg] at hl
  refine hl.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop (-e))] with n hn
  have : (a n : ℂ) + e ≠ 0 := by exact_mod_cast (show a n + e ≠ 0 by linarith)
  push_cast
  field_simp; ring

open scoped NNReal in
/-- Short-test formula for fixed width. -/
private lemma compact_limit (hw : IsLieWave S h W) (hb : ShortTest B) (hd : ContDiff ℝ ∞ B) :
    ∃ σ : ℕ → Measure G, (∀ n, IsFiniteMeasure (σ n)) ∧ (∀ n, IsCentralMeasure (σ n)) ∧
      (∀ n, (σ n).map (·⁻¹) = σ n) ∧
      ∀ v : C(G, ℂ), v ∈ trig G → v 1 = 0 →
        Tendsto (fun n => ∫ g, v g ∂σ n) atTop
          (𝓝 (W.L (fun z => shortCorr B z.1.toAdd * v z.2))) := by
  let d := shortCoeff (spectralMeasure S 1 1) 1 B
  let a (n : ℕ) : ℝ≥0 := ⟨n + (|d| + 1), by positivity⟩
  have ha : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hr : HasResolvent (D S h B) d := hw.spectrum.resolvent B hb
  choose μ hp hc hi hm using fun n => hr.exists_measure (a n)
    (by change |d| < n + (|d| + 1); linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨fun n => a n • μ n, fun n => by infer_instance,
    fun n g => by rw [mapOrZero_smul, hc n g],
    fun n => by
      rw [Measure.map_smul, (mapOrZero_eq_self_iff.mp (hi n)).2]
      exact (mapOrZero_eq_self_iff.mp (hi n)).1, ?_⟩
  intro v hv hv₀
  have hf := mem_trig_iff_finite_fourier_support.mp hv
  let s := hf.toFinset
  have hs : ∀ ρ ∉ s, ρ.fourier v = 0 := by simp [s]
  rw [corr_trig hw hb hd hv hs]
  refine (tendsto_finsetSum s (fun ρ _ =>
    (tendsto_coeff _ ha d (D S h B ρ)).const_mul (ρ.proj v 1))).congr fun n => ?_
  rw [integral_smul_nnreal_measure, int_trig (hc n) hs, NNReal.smul_def,
    Complex.real_smul, Finset.mul_sum]
  have hsum : ∑ ρ ∈ s, ρ.proj v 1 = 0 := by
    rw [← ContinuousMap.sum_apply, sum_proj_eq_of_fourier hs, hv₀]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero, hm]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- The scaled test. -/
def phi (B : ℝ → ℝ) (ε x : ℝ) := shortCorr B (x / ε)

private lemma corr_dilate {ε : ℝ} (hε : 0 < ε) (B : ℝ → ℝ) :
    shortCorr (fun x => B (ε⁻¹ * x) / Real.sqrt ε) = phi B ε := by
  ext x
  simp only [shortCorr, phi, mul_add, div_mul_div_comm, Real.mul_self_sqrt hε.le,
    integral_div]
  simp only [div_eq_inv_mul]
  have h := volume.integral_comp_inv_smul_of_nonneg (fun y => B y * B (y + ε⁻¹ * x)) hε.le
  simp [smul_eq_mul] at h
  rw [h, inv_mul_cancel_left₀ hε.ne']

open scoped Pointwise in
private lemma eventually_dilate (hn : 0 ≤ B) (hd : ContDiff ℝ ∞ B)
    (hk : HasCompactSupport B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ U, ShortTest U ∧ ContDiff ℝ ∞ U ∧
      Metric.diam (tsupport U) < δ ∧ shortCorr U = phi B ε := by
  have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const
    (Metric.diam (tsupport B))
  rw [zero_mul] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds
    (lt_min hδ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))))] with ε (hε : 0 < ε) hε'
  let U (x) := B (ε⁻¹ * x) / Real.sqrt ε
  have hc : IsCompact (ε • tsupport B) := hk.image (continuous_const_smul _)
  have hs : tsupport U ⊆ ε • tsupport B := by
    refine closure_minimal (fun x (hx : U x ≠ 0) => mem_smul_set.mpr
      ⟨ε⁻¹ * x, subset_tsupport _ ?_, ?_⟩) hc.isClosed
    · intro (he : B _ = 0); exact hx (by simp [U, he])
    · rw [smul_eq_mul, mul_inv_cancel_left₀ hε.ne']
  have hm := Metric.diam_mono hs hc.isBounded
  rw [diam_smul₀, Real.norm_of_nonneg hε.le] at hm
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp (hm.trans_lt hε')
  have hdU : ContDiff ℝ ∞ U := (hd.comp (contDiff_const.mul contDiff_id)).div_const _
  refine ⟨U, shortTest_of_smooth (fun x => div_nonneg (hn _) (Real.sqrt_nonneg _))
    (hdU.of_le ?_) (hc.of_isClosed_subset (isClosed_tsupport _) hs) hd₂,
    hdU, hd₁, corr_dilate hε B⟩
  norm_cast

/-- Paper 1, `wave:gap`, compact limit. (No normalization needed.) -/
theorem compactLimit (hw : IsLieWave S h W)
    (hn : 0 ≤ B) (hd : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ v : C(G, ℂ), v ∈ trig G →
        IsGroupTest (fun z : TimeGroup G => phi B ε z.1.toAdd * v z.2)) ∧
      ∃ σ : ℕ → Measure G, (∀ n, IsFiniteMeasure (σ n)) ∧ (∀ n, IsCentralMeasure (σ n)) ∧
        (∀ n, (σ n).map (·⁻¹) = σ n) ∧
        ∀ v : C(G, ℂ), v ∈ trig G → v 1 = 0 →
          Tendsto (fun n => ∫ g, v g ∂σ n) atTop
            (𝓝 (W.L (fun z => phi B ε z.1.toAdd * v z.2))) := by
  filter_upwards [eventually_dilate hn hd hk one_pos] with ε ⟨U, hb, hdU, _, he⟩
  rw [← he]
  exact ⟨fun _ hv => test_trig (corr_smooth hdU hb.compact) hb.corr_compactC hv,
    compact_limit hw hb hdU⟩

omit [BorelSpace G] in
/-- Paper 1, `wave:gap`, divergence. Even uniform in the irrep. -/
theorem divergence (hw : IsLieWave S h W)
    (hn : 0 ≤ B) (hd : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
    (hunit : shortCorr B 0 = 1)
    (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : UDual G,
      let f := fun z : TimeGroup G => phi B ε z.1.toAdd * ρ.char z.2 / ρ.dim
      IsGroupTest f ∧ ∃ d : ℝ, C ≤ d ∧ -W.L f = (d : ℂ) := by
  obtain ⟨δ, hδ, hc⟩ := hw.spectrum.scalar.short_gap hw.spectrum.sparse C
  filter_upwards [eventually_dilate hn hd hk hδ] with ε ⟨U, hb, hdU, hu, he⟩ ρ
  have ht := Wave.test_char ρ.urep (corr_smooth hdU hb.compact) hb.corr_compactC
  rw [← he]
  simp only [div_eq_inv_mul]
  refine ⟨ht.const_smul ((ρ.dim : ℂ)⁻¹), D S h U ρ, le_trans
    (hc U hb (by simp [he, phi, hunit]) hu) ((hw.spectrum.resolvent U hb).le ρ), ?_⟩
  change - W.L ((ρ.dim : ℂ)⁻¹ •
    (fun z : TimeGroup G => shortCorr U z.1.toAdd * ρ.urep.char z.2)) = _
  rw [hw.smul _ ht, corr_char hw hb hdU ρ]
  have hdim : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  rw [inv_mul_cancel_left₀ hdim, neg_neg]

/-- Slice jump as limit of short-time evaluations, themselves positive off the identity.
Tests needn't have compact support (e.g. a smooth test solely on G). -/
theorem sliceLimit (hw : IsWaveForm W)
    (hn : 0 ≤ B) (hd : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
    (hunit : shortCorr B 0 = 1)
    {v : TimeGroup G → ℂ} (hv : Smooth v) (hv₀ : 1 ∉ tsupport v) :
    let p (ε : ℝ) (z : TimeGroup G) := phi B ε z.1.toAdd
    let f (ε) (z) := (p ε z : ℂ) * v z
    let slice := {z : TimeGroup G | z.1.toAdd = 0}
    IntegrableOn v slice W.Ω ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z, 0 ≤ p ε z) ∧ IsGroupTest (f ε) ∧
        Integrable (f ε) W.Ω ∧ W.L (f ε) = ∫ z, f ε z ∂W.Ω) ∧
      Tendsto (fun ε => W.L (f ε)) (𝓝[>] 0) (𝓝 (∫ z in slice, v z ∂W.Ω)) := by
  intro p f slice
  let limit := slice.indicator v
  have ms : MeasurableSet slice := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  let K := {z : TimeGroup G | z.1.toAdd ∈ Icc (-1) 1} ∩ tsupport v
  have hK : IsCompact K :=
    (TimeGroup.isProperMap_time.isCompact_preimage isCompact_Icc).inter_right (isClosed_tsupport v)
  have h₁ : (1 : TimeGroup G) ∉ K := fun h => hv₀ h.2
  have hmass := hw.finiteOffOne.lt_top hK h₁
  let b := K.indicator (fun z => ‖v z‖)
  have hb : Integrable b W.Ω := by
    apply (integrable_indicator_iff hK.measurableSet).mpr
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuous.norm.continuousOn
    exact (show IntegrableOn (fun _ => C) K W.Ω from integrableOn_const hmass.ne).mono'
      hv.continuous.norm.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono hC)
  have hpoint (z) : Tendsto (fun ε => f ε z) (𝓝[>] 0) (𝓝 (limit z)) := by
    apply tendsto_nhds_of_eventually_eq
    by_cases hz : z.1.toAdd = 0
    · exact Eventually.of_forall fun ε => by simp [limit, f, p, phi, hz, hunit, indicator_of_mem (show z ∈ slice from hz)]
    filter_upwards [eventually_dilate hn hd hk (abs_pos.mpr hz)] with ε ⟨U, hu, _, hs, he⟩
    have : p ε z = 0 := by
      unfold p
      rw [← he]
      exact not_ne_iff.mp fun h => hs.not_ge (hu.corr_span h)
    simp [limit, indicator_of_notMem (show z ∉ slice from hz), f, this]

  have main : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z, ‖f ε z‖ ≤ b z) ∧
      (∀ z, 0 ≤ p ε z) ∧ IsGroupTest (f ε) ∧ Integrable (f ε) W.Ω ∧
        W.L (f ε) = ∫ z, f ε z ∂W.Ω := by
    filter_upwards [eventually_dilate hn hd hk one_pos] with ε ⟨U, hu, hdU, hs, he⟩
    have hp : p ε = fun z => shortCorr U z.1.toAdd := by unfold p; rw [he]
    have hf : IsGroupTest (f ε) := by
      unfold f
      rw [hp]
      exact (TimeGroup.isGroupTest_time (corr_smooth hdU hu.compact) hu.corr_compactC).mul_right hv
    have hsupp : Function.support (f ε) ⊆ K := by
      intro z (hz : f ε z ≠ 0)
      unfold f at hz
      rw [hp, mul_ne_zero_iff, Complex.ofReal_ne_zero] at hz
      exact ⟨abs_le.mp ((hu.corr_span hz.1).trans hs.le), subset_tsupport _ hz.2⟩
    have hne : 1 ∉ tsupport (f ε) := fun h => h₁ (closure_minimal hsupp hK.isClosed h)
    refine ⟨?_, by rw [hp]; exact fun _ => hu.corr_nonneg _, hf,
      hw.finiteOffOne.integrable hf.continuous hf.hasCompactSupport hne, hw.off hf hne⟩
    intro z
    unfold b
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      unfold f
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu.corr_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hu.corr_le _).trans (by simp [he, phi, hunit]))
    · simp [h, Function.notMem_support.mp (mt (@hsupp z) h)]
  refine ⟨(integrable_indicator_iff ms).mp ?_, main.mono (fun _ h => h.2), ?_⟩
  · refine hb.mono' (hv.continuous.aestronglyMeasurable.indicator ms) (ae_of_all _ fun z => ?_)
    exact le_of_tendsto ((hpoint z).norm) (main.mono fun _ h => h.1 z)
  · rw [← integral_indicator ms]
    refine (tendsto_integral_filter_of_dominated_convergence b
      (main.mono fun _ h => h.2.2.2.1.aestronglyMeasurable)
      (main.mono fun _ h => ae_of_all _ h.1) hb (ae_of_all _ hpoint)).congr'
      (main.mono fun _ h => h.2.2.2.2.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveIntro

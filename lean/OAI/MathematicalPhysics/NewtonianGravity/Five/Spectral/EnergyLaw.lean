module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral.Affinity
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Energy law and lifetime bounds (§9)

* No need for a separate projection-valued spectral measure. We prove a
  version of Bochner's theorem for a continuous unit-vector orbit with
  stationary inner products, via time cuts and Plancherel. This gives
  existence of the law defined by the characteristic function.
* Control moments of that law by the graph norm (`spread_pure`), via
  strong differentiation for pure states in the operator domain.
* For general states, use the characteristic function to bound overlaps
  from below in terms of variance (`lower`). Also show that vanishing
  positive-time overlaps imply vanishing probability in any window of
  width O(h), using Gaussian Fourier smoothing (`window`).
* As in the paper use Hellinger affinity to compare overlap with the lifetime
  laws. We do this directly on Husimi laws: bound overlap by affinity
  of the two Husimi laws, use upper semicontinuity from `Spectral.Affinity`,
  then map to remaining lifetime at the limit.
* This combines with the energy estimates and the H¹ and Dirichlet results
  of that file to prove all `Limit` assertions (`limit`), without restricting
  the launches to the finite-lifetime part ahead of time.

All claims are under the specified inputs (well-posedness or propagation
when needed). See `Spectral` and `Propagation` for assembly.
-/

noncomputable section
open Filter MeasureTheory Set OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Real Topology
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

open scoped FastWave FastNormed

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Vector Plancherel -/

omit [CompleteSpace H] in
lemma inner_real (x : H) : ⟪x, x⟫_ℂ = (↑(‖x‖ ^ 2) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

lemma inner_plancherel {f g : ℝ → H} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ = ∫ t, ⟪f t, g t⟫_ℂ := by
  have h := Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine (integral_congr_ae ?_).symm
    filter_upwards [fourier_rep _ hf₂.coeFn_toLp hf, fourier_rep _ hg₂.coeFn_toLp hg]
      with x h₁ h₂
    rw [h₁, h₂]
  · refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]

lemma plancherel {f : ℝ → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 :=
  have h := (Lp.memLp _).ae_eq (fourier_rep _ hf₂.coeFn_toLp hf)
  ⟨h.norm.integrable_sq, by
    simpa only [inner_real, integral_complex_ofReal, Complex.ofReal_inj] using
      inner_plancherel hf hf₂ hf hf₂⟩

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
lemma cut {f : ℝ → H} (hf : Continuous f) (a b : ℝ) :
    Integrable ((Ioo a b).indicator f) ∧ MemLp ((Ioo a b).indicator f) 2 := by
  rw [integrable_indicator_iff measurableSet_Ioo, memLp_indicator_iff_restrict measurableSet_Ioo,
    memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ⟨hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self,
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self⟩

public lemma plancherel_cut {f : ℝ → H} (hf : Continuous f) (a b : ℝ) :
    let g := (Ioo a b).indicator f
    Integrable (fun ξ => ‖𝓕 g ξ‖ ^ 2) ∧
    ∫ ξ, ‖𝓕 g ξ‖ ^ 2 = ∫ t in Ioo a b, ‖f t‖ ^ 2 := by
  obtain ⟨h, h'⟩ := cut hf a b
  obtain ⟨i, e⟩ := plancherel h h'
  refine ⟨i, e.trans ?_⟩
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo a b <;> simp [ht]

/-! ## Measure with given characteristic function -/

lemma fourier_corr {f : ℝ → H} (hf : Integrable f) (hf₂ : MemLp f 2) (s : ℝ) :
    charFun (volume.withDensity fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2)) (2 * π * s) =
      ∫ t, ⟪f t, f (t + s)⟫_ℂ := by
  have hs := measurePreserving_add_right volume s
  refine Eq.trans ?_ (inner_plancherel hf hf₂ (hs.integrable_comp_of_integrable hf)
    (hf₂.comp_measurePreserving hs))
  have hm := (plancherel hf hf₂).1.aemeasurable.ennreal_ofReal
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have e : 𝓕 (fun t => f (t + s)) ξ = Real.fourierChar (⟪s, ξ⟫_ℝ) • 𝓕 f ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) f s) ξ
  have he : ⟪ξ, 2 * π * s⟫_ℝ = 2 * π * ⟪s, ξ⟫_ℝ := by
    rw [← smul_eq_mul, real_inner_smul_right, real_inner_comm]
  beta_reduce
  rw [ENNReal.toReal_ofReal (sq_nonneg _), e, Circle.smul_def, Real.fourierChar_apply,
    inner_smul_right, inner_real, Complex.real_smul, he, mul_comm]

-- Triangle (overlap of shifted intervals).
def tri (s : ℝ) := volume.real (Ioo (0 : ℝ) 1 ∩ (· + s) ⁻¹' Ioo 0 1)

-- Scale the argument by N, cut to the unit interval, take the induced probability law on
-- frequency (rescaled by 2π/N). Its characteristic function is the target g
-- times a triangular cutoff tending pointwise to 1.
lemma approx {p : ℝ → H} {g : ℝ → ℂ} (hp : Continuous p) (hn : ∀ x, ‖p x‖ = 1)
    (hg : ∀ x t, ⟪p x, p (x + t)⟫_ℂ = g t) {N : ℝ} (hN : 0 < N) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun ν t = tri (t / N) • g t := by
  let f (x : ℝ) := p (N * x)
  let u := (Ioo (0 : ℝ) 1).indicator f
  let μ := volume.withDensity (fun ξ => ENNReal.ofReal (‖𝓕 u ξ‖ ^ 2))
  have hc : Continuous f := hp.comp (continuous_const.mul continuous_id)
  have : IsProbabilityMeasure μ := by
    obtain ⟨hi, he⟩ := plancherel_cut hc 0 1
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _), he]
    simp [f, hn]
  let ν : ProbabilityMeasure ℝ := ⟨μ, this⟩
  refine ⟨ν.map (2 * π / N * ·), fun t => ?_⟩
  obtain ⟨h, h'⟩ := cut hc 0 1
  rw [ProbabilityMeasure.toMeasure_map, charFun_map_mul,
    div_mul_eq_mul_div, mul_div_assoc, tri, ← setIntegral_const, ← integral_indicator
      (measurableSet_Ioo.inter ((measurable_add_const _) measurableSet_Ioo))]
  refine (fourier_corr h h' (t / N)).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · by_cases hy : x + t / N ∈ Ioo (0 : ℝ) 1
    · have e : N * (x + t / N) = N * x + t := by rw [mul_add, mul_div_cancel₀ _ hN.ne']
      simp [-preimage_add_const_Ioo, hx, hy, f, e, hg]
    · simp [-preimage_add_const_Ioo, hx, hy]
  · simp [hx]

lemma bochner {p : ℝ → H} {g : ℝ → ℂ} (hp : Continuous p) (hn : ∀ x, ‖p x‖ = 1)
    (hg : ∀ x t, ⟪p x, p (x + t)⟫_ℂ = g t) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun ν t = g t := by
  have hc : Continuous g := (continuous_const.inner hp).congr (by simpa using hg 0)
  have ht : Continuous tri := by
    unfold tri
    simp_rw [preimage_add_const_Ioo, Ioo_inter_Ioo, Real.volume_real_Ioo]
    fun_prop
  choose μ hμ using fun n : ℕ => approx hp hn hg (N := ↑(n + 1)) (by positivity)
  have h (t : ℝ) : Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (g t)) := by
    simp_rw [hμ]
    conv_rhs => rw [← one_smul ℝ (g t), show (1 : ℝ) = tri 0 by simp [tri]]
    exact ((ht.tendsto _).comp ((tendsto_const_div_atTop_nhds_zero_nat _).comp
      (tendsto_add_atTop_nat 1))).smul_const _
  -- Lévy tightness and Prokhorov
  have hk : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa using! isTightMeasureSet_of_tendsto_charFun hc.continuousAt h
  obtain ⟨ν, -, φ, hm, hv⟩ := hk.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, fun t => tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hv t)
    ((h t).comp hm.tendsto_atTop)⟩

omit [CompleteSpace H] in
lemma unit_dist {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - x‖ ^ 2 = 2 * (1 - RCLike.re ⟪x, y⟫_ℂ) := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hx, hy]
  ring

lemma orbit_law {A : H → H → Prop} {h : ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (he : IsEvolution A h U) (ψ : Ensemble H) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun ν t = ∑' n, ⟪ψ.vec n, U (-h * t) (ψ.vec n)⟫_ℂ := by
  let p (t : ℝ) := (ψ.map (U t).toLinearIsometry).purify
  have hn t : ‖p t‖ = 1 := Ensemble.norm_purify _
  have hc : Continuous p := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hi : Continuous fun y => ⟪p x, p y⟫_ℂ := by
      simp_rw [← (LP.hasSum_inner _ _).tsum_eq]
      change Continuous fun y => ∑' n, ⟪U x (ψ.vec n), U y (ψ.vec n)⟫_ℂ
      refine continuous_tsum (fun n => continuous_const.inner (he.continuous _))
        ψ.mass_one.summable fun n y => (norm_inner_le_norm ..).trans ?_
      rw [sq, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hi' : Continuous fun y => ‖p y - p x‖ ^ 2 := by
      simp_rw [unit_dist (hn _) (hn _)]
      exact continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hi))
    simpa using (hi'.tendsto x).sqrt
  refine bochner (p := fun t => p (-h * t)) (hc.comp (continuous_const.mul continuous_id))
    (fun _ => hn _) fun x t => ?_
  rw [← (LP.hasSum_inner _ _).tsum_eq]
  refine tsum_congr fun n => ?_
  change ⟪U _ (ψ.vec n), U _ (ψ.vec n)⟫_ℂ = _
  rw [mul_add, he.add, LinearIsometryEquiv.inner_map_map]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : System E} {h : ℝ}

lemma isLaw (hw : WellPosed S.pot h) (ψ : State E) : IsLaw S h ψ (law S h ψ) :=
  Classical.epsilon_spec (show ∃ ν, IsLaw S h ψ ν from orbit_law hw.isEvolution ψ)

public theorem law_spec (hw : WellPosed S.pot h) (ψ : State E) (ν : ProbabilityMeasure ℝ) :
    IsLaw S h ψ ν ↔ ν = law S h ψ :=
  ⟨fun hν => ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext fun t =>
    (hν t).trans (isLaw hw ψ t).symm)), fun e => e.symm ▸ isLaw hw ψ⟩

/-! ## Identification as trace -/

variable {ι : Type}

public theorem trace (S : System E) (h : ℝ) (ψ : State E) (t : ℝ)
    (e : HilbertBasis ι ℂ (Wave E)) :
    HasSum (fun i => ⟪e i, ψ.density (evolution S.pot h t (e i))⟫_ℂ)
      (overlap S h ψ t) :=
  ψ.trace (evolution S.pot h t).toLinearIsometry.toContinuousLinearMap e

/-! ## Moments -/

local notation "𝓲" => Complex.I
local notation "cis" => cisH 1

lemma centered (ν : Measure ℝ) (c t : ℝ) :
    ∫ x, cis (t * (x - c)) ∂ν = cis (t * -c) * charFun ν t := by
  rw [charFun_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [sub_eq_neg_add, mul_add, cisH_add]
  simp [cisH]

lemma deficit (ν : ProbabilityMeasure ℝ) (c t : ℝ) :
    Integrable (fun x => ‖cis (t * (x - c)) - 1‖ ^ 2) ν ∧
    ∫ x, ‖cis (t * (x - c)) - 1‖ ^ 2 ∂ν =
      2 * (1 - RCLike.re (cis (t * -c) * charFun ν t)) := by
  have hi : Integrable (fun x => cis (t * (x - c))) ν :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => (norm_cisH ..).le)
  simp_rw [unit_dist norm_one (norm_cisH ..), RCLike.inner_apply', map_one, one_mul]
  constructor
  · exact ((integrable_const _).sub hi.re).const_mul _
  · rw [integral_const_mul, integral_sub (integrable_const _) hi.re, integral_re hi,
      centered]
    simp

lemma cis_deriv (a : ℝ) :
    HasDerivAt (fun t => cis (t * a)) (𝓲 * a) 0 := by
  simpa [cisH, mul_comm 𝓲] using
    ((((hasDerivAt_id' (0 : ℝ)).mul_const a).ofReal_comp).mul_const 𝓲).cexp

omit [CompleteSpace H] in
lemma slope_norm {f : ℝ → H} {x : H} (hf : HasDerivAt f (𝓲 • x) 0) :
    Tendsto (fun t => (t⁻¹) ^ 2 * ‖f t - f 0‖ ^ 2) (𝓝[>] 0) (𝓝 (‖x‖ ^ 2)) := by
  simpa only [zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Complex.norm_I, one_mul]
    using ((hf.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).norm.pow 2)

omit [CompleteSpace H] in
/-- Control of second moment from strong derivative. -/
lemma second_moment (ν : ProbabilityMeasure ℝ) (c : ℝ)
    {f : ℝ → H} (hc : ∀ t, charFun ν t = ⟪f 0, f t⟫_ℂ) (hn : ∀ t, ‖f t‖ = 1)
    {y : H} (hf : HasDerivAt f (𝓲 • y) 0) :
    Integrable (fun x => (x - c) ^ 2) ν ∧
    ∫ x, (x - c) ^ 2 ∂ν ≤ ‖y - (c : ℂ) • f 0‖ ^ 2 := by
  -- Center both curves (in H and scalar). Their squared increments match
  -- after integration; apply Fatou to the squared difference quotients.
  have hd := (cis_deriv (-c)).smul hf
  rw [zero_mul, cisH_zero, one_smul, Complex.ofReal_neg, mul_smul, neg_smul, ← smul_add,
    ← sub_eq_add_neg] at hd
  change HasDerivAt (fun t => cis (t * -c) • f t) _ _ at hd
  refine fatou (fun t x => (t⁻¹) ^ 2 * ‖cis (t * (x - c)) - 1‖ ^ 2) ?_ ?_ ?_
  · exact fun t _ => ⟨(deficit ν c t).1.const_mul _,
      .of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  · refine (slope_norm hd).congr (fun t => ?_)
    have hu : ‖cis (t * -c) • f t‖ = 1 := by rw [norm_smul, hn, norm_cisH, mul_one]
    rw [integral_const_mul, (deficit ν c t).2,
      zero_mul, cisH_zero, one_smul, unit_dist (hn _) hu, inner_smul_right, hc]
  · refine .of_forall fun x => ?_
    simpa [-Complex.ofReal_sub] using slope_norm (x := (↑(x - c) : ℂ)) (cis_deriv (x - c))

open ProbabilityTheory

lemma sd_le (ν : ProbabilityMeasure ℝ) {d : ℝ} (hd : 0 ≤ d) :
    sd ν ≤ ENNReal.ofReal d ↔ MemLp id 2 ν.toMeasure ∧ variance id ν ≤ d ^ 2 := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, sd, ← ENNReal.rpow_mul_natCast,
    show 1 / 2 * (↑(2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← ENNReal.ofReal_pow hd]
  by_cases hm : MemLp id 2 ν.toMeasure
  · rw [← ofReal_variance hm, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), and_iff_right hm]
  · rw [evariance_eq_top (by fun_prop) hm]
    simp [hm]

lemma spread (ν : ProbabilityMeasure ℝ) (c : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hm : Integrable (fun x => (x - c) ^ 2) ν ∧ ∫ x, (x - c) ^ 2 ∂ν ≤ d ^ 2) :
    sd ν ≤ ENNReal.ofReal d ∧ |(∫ x, x ∂ν) - c| ≤ d := by
  have h : MemLp (fun x => id x - c) 2 ν :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hm.1
  have h' : MemLp id 2 ν.toMeasure := by
    simpa [Pi.add_def] using! h.add (memLp_const c)
  have e := variance_eq_sub h
  rw [variance_sub_const h'.aestronglyMeasurable, integral_sub (h'.integrable one_le_two)
    (integrable_const _),
    integral_const, probReal_univ, one_smul] at e
  change variance id ν = (∫ x, (x - c) ^ 2 ∂ν) - ((∫ x, x ∂ν) - c) ^ 2 at e
  rw [sd_le ν hd, ← sq_le_sq₀ (abs_nonneg _) hd, sq_abs]
  exact ⟨⟨h', by rw [e]; exact (sub_le_self _ (sq_nonneg _)).trans hm.2⟩,
    (sub_nonneg.mp (e ▸ variance_nonneg id ν)).trans hm.2⟩

omit [CompleteSpace H] in
lemma orbit_deriv {A : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (he : IsEvolution A h U) (hh : 0 < h)
    {x y : H} (hx : A x y) :
    HasDerivAt (fun t => U (-h * t) x) (𝓲 • y) 0 := by
  have hd := (he.equation hx _).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul (-h))
  have e : (↑(-h) : ℂ) * (-𝓲 / h) = 𝓲 := by
    rw [Complex.ofReal_neg, neg_div, neg_mul_neg, mul_div_cancel₀]
    exact_mod_cast hh.ne'
  rw [mul_one, mul_zero, he.zero, ← Complex.coe_smul, smul_smul, e] at hd
  exact hd

lemma overlap_pure (S : System E) (h : ℝ) (x : Wave E) (hx : ‖x‖ = 1) (t : ℝ) :
    overlap S h (Ensemble.pure x hx) t = ⟪x, evolution S.pot h t x⟫_ℂ := by
  rw [overlap, tsum_eq_single 0]
  · rfl
  · intro n hn
    simp [Ensemble.pure, hn]

/-- Scaled spread and mean error estimated directly in graph norm. -/
public theorem spread_pure (hw : WellPosed S.pot h) (hh : 0 < h)
    {x y : Wave E} (hx : ‖x‖ = 1) (hy : graph S.pot h x y) (c : ℝ) :
    MemLp id 2 (law S h (Ensemble.pure x hx)).toMeasure ∧
    scaled S h (Ensemble.pure x hx) ≤ ENNReal.ofReal (‖y - (c : ℂ) • x‖ / h) ∧
    |(∫ z, z ∂law S h (Ensemble.pure x hx)) - c| ≤ ‖y - (c : ℂ) • x‖ := by
  have he := hw.isEvolution
  let f t := evolution S.pot h (-h * t) x
  have h0 : f 0 = x := by dsimp [f]; rw [mul_zero, he.zero]
  have hc t : charFun (law S h (Ensemble.pure x hx)) t = ⟪f 0, f t⟫_ℂ := by
    rw [h0, isLaw hw _ _, overlap_pure]
  have hi := second_moment _ c hc (fun t => (LinearIsometryEquiv.norm_map _ _).trans hx)
    (orbit_deriv he hh hy)
  rw [h0] at hi
  obtain ⟨hs, hm⟩ := spread _ _ (norm_nonneg _) hi
  rw [scaled, ENNReal.ofReal_div_of_pos hh]
  exact ⟨((sd_le _ (norm_nonneg _)).mp hs).1, ENNReal.div_le_div_right hs _, hm⟩

lemma lower_cf (ν : ProbabilityMeasure ℝ) {d : ℝ} (hd : 0 ≤ d) (hs : sd ν ≤ ENNReal.ofReal d)
    (t : ℝ) :
    1 - (d * t) ^ 2 / 2 ≤ ‖charFun ν t‖ := by
  obtain ⟨hm, he⟩ := (sd_le ν hd).mp hs
  rw [variance_eq_integral (by fun_prop)] at he
  let c : ℝ := ∫ x, x ∂ν
  have hi := (hm.sub (memLp_const c)).integrable_sq
  obtain ⟨ha, hb⟩ := deficit ν c t
  have h : 2 * (1 - RCLike.re (cis (t * -c) * charFun ν t)) ≤ t ^ 2 * d ^ 2 := by
    rw [← hb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono ha (hi.const_mul _) fun x => ?_
    change ‖cis (t * (x - c)) - 1‖ ^ 2 ≤ t ^ 2 * (x - c) ^ 2
    rw [cisH, div_one, mul_comm _ 𝓲, ← mul_pow, ← sq_abs (t * (x - c))]
    exact pow_le_pow_left₀ (norm_nonneg _) Real.norm_exp_I_mul_ofReal_sub_one_le _
  have e := RCLike.re_le_norm (cis (t * -c) * charFun ν t)
  rw [norm_mul, norm_cisH, one_mul] at e
  refine le_trans ?_ e
  rw [sub_le_comm, le_div_iff₀' zero_lt_two, mul_comm d, mul_pow]
  exact h

lemma cf_overlap (hw : WellPosed S.pot h) (hh : 0 < h) (ψ : State E) (t : ℝ) :
    charFun (law S h ψ) (t / h) = overlap S h ψ (-t) := by
  rw [isLaw hw _ _, neg_mul, mul_div_cancel₀ _ hh.ne']

/-- The quadratic lower bound from centering the energy law. -/
lemma lower (hw : WellPosed S.pot h) (hh : 0 < h) (ψ : State E) {d : ℝ}
    (hd : 0 ≤ d) (hs : scaled S h ψ ≤ ENNReal.ofReal d) (t : ℝ) :
    1 - (d * t) ^ 2 / 2 ≤ ‖overlap S h ψ t‖ := by
  rw [scaled, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hd] at hs
  have e := lower_cf _ (mul_nonneg hd hh.le) hs (-t / h)
  rwa [cf_overlap hw hh, neg_neg, mul_assoc, mul_div_cancel₀ _ hh.ne', mul_neg, neg_sq] at e

/-! ## Vanishing of energy windows -/

local notation "G" => gaussianReal 0 1

lemma window_bound (ν : ProbabilityMeasure ℝ) (c : ℝ) (hh : 0 < h) (C : ℝ) :
    ν.toMeasure.real (Metric.closedBall c (C * h)) ≤
      (∫ t, ‖charFun ν (t / h)‖ ∂G) / Real.exp (-(C ^ 2 / 2)) := by
  -- Fourier transform of the Gaussian is again positive.
  have e (x : ℝ) :
      (∫ t, cis (t / h * (x - c)) ∂G) = ↑(Real.exp (-(((x - c) / h) ^ 2 / 2))) := by
    refine Eq.trans (b := charFun G ((x - c) / h)) ?_ ?_
    · rw [charFun_apply]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have : t / h * (x - c) = ⟪t, (x - c) / h⟫_ℝ := by simp; ring
      simp [this, cisH]
    · rw [charFun_gaussianReal]
      simp
  let f (x t : ℝ) := cis (t / h * (x - c))
  have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hi : Integrable (Function.uncurry f) (ν.toMeasure.prod G) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (.of_forall fun _ => (norm_cisH ..).le)
  have hl := norm_integral_le_integral_norm (μ := G) (fun t => ∫ x, f x t ∂ν)
  rw [← integral_integral_swap hi] at hl
  unfold f at hl
  simp_rw [e, integral_complex_ofReal, Complex.norm_real, centered, norm_mul, norm_cisH,
    one_mul] at hl
  -- Thus control the window mass by comparison with the Fourier integral.
  rw [le_div_iff₀' (Real.exp_pos _)]
  refine le_trans ?_ ((le_abs_self _).trans hl)
  have hig := hi.integral_prod_left.re
  simp only [Function.uncurry_apply_pair, f, e, RCLike.re_to_complex, Complex.ofReal_re] at hig
  refine (setIntegral_ge_of_const_le_real measurableSet_closedBall (measure_ne_top _ _) ?_
    hig.integrableOn).trans (setIntegral_le_integral hig (.of_forall fun _ => (Real.exp_pos _).le))
  intro x hx
  rw [Real.exp_le_exp, neg_le_neg_iff]
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have : |(x - c) / h| ≤ C := by rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (this.trans (le_abs_self _))) zero_le_two

/-- If all fixed positive-time overlaps tend to zero, the energy probabilities
in *any* windows with width of order h tend to zero as well.
Uses Gaussian smoothing (to test windows by absolute overlaps). -/
lemma window {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} {ψ : ι → State E}
    (hw : ∀ r, 0 < r → WellPosed S.pot r)
    (hh : ∀ᶠ i in l, 0 < h i)
    (ho : ∀ t : ℝ, 0 < t → Tendsto (fun i => ‖overlap S (h i) (ψ i) t‖) l (𝓝 0))
    (c : ι → ℝ) (C : ℝ) :
    Tendsto (fun i => (law S (h i) (ψ i)).toMeasure.real
      (Metric.closedBall (c i) (C * h i))) l (𝓝 0) := by
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have he : Tendsto (fun i => ∫ t, ‖charFun (law S (h i) (ψ i)) (t / h i)‖ ∂G) l
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => .of_forall fun _ => by rw [norm_norm]; exact norm_charFun_le_one _)
      (integrable_const _) ?_
    filter_upwards [Measure.ae_ne G 0] with t ht
    rcases ht.lt_or_gt with ht | ht
    · exact (ho _ (neg_pos.mpr ht)).congr' (hh.mono fun i hi =>
        congrArg norm (cf_overlap (hw _ hi) hi _ _).symm)
    · refine (ho _ ht).congr' (hh.mono fun i hi => ?_)
      have e := cf_overlap (hw _ hi) hi (ψ i) (-t)
      rw [neg_neg, neg_div, charFun_neg] at e
      rw [← e, RCLike.norm_conj]
  have he' := he.div_const (Real.exp (-(C ^ 2 / 2)))
  rw [integral_zero, zero_div] at he'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
    (.of_forall fun _ => measureReal_nonneg) (hh.mono fun i hi => window_bound _ _ hi _)

/-! ## Overlap via affinity -/

section

variable {X : Type} [MeasureSpace X]

lemma wave_bound (u v : Wave X) : ‖⟪u, v⟫_ℂ‖ ≤ affinity (sqLaw u) (sqLaw v) := by
  have hu := (Lp.stronglyMeasurable u).measurable.norm
  have hv := (Lp.stronglyMeasurable v).measurable.norm
  rw [Wave.inner_eq, sqLaw, sqLaw, affinity_density hu (fun _ => norm_nonneg _)
    (Lp.memLp u).norm hv (fun _ => norm_nonneg _) (Lp.memLp v).norm]
  simpa only [norm_mul, RCLike.norm_conj] using
    norm_integral_le_integral_norm (μ := volume) (fun x => conj (u x) * v x)

omit [CompleteSpace H] in
lemma ensemble_bound (φ ψ : Ensemble H) (T : H →ₗᵢ[ℂ] Wave X) :
    ‖∑' n, ⟪φ.vec n, ψ.vec n⟫_ℂ‖ ≤ affinity (φ.map T).law.toMeasure (ψ.map T).law := by
  refine le_ciInf fun b => ?_
  let x := φ.map T
  let y := ψ.map T
  have hx := x.hasSum_integral (b.integrable _)
  have hy := y.hasSum_integral (b.reciprocal.integrable _)
  refine tsum_of_norm_bounded ((hx.add hy).div_const 2) (fun n => ?_)
  rw [← T.inner_map_map]
  exact (wave_bound _ _).trans (affinity_le _ _ b)

end

lemma norm_overlap_le (S : System E) (h : ℝ) (ψ : State E) (t : ℝ) :
    ‖overlap S h ψ t‖ ≤ 1 := by
  suffices ‖⟪ψ.purify, (S.evolve h t ψ).purify⟫_ℂ‖ ≤ 1 from
    (congrArg norm (LP.hasSum_inner ..).tsum_eq).trans_le this
  exact (norm_inner_le_norm ..).trans (by rw [Ensemble.norm_purify, Ensemble.norm_purify, mul_one])

lemma overlap_bound (S : System E) (h : ℝ) (ψ : State E) (t : ℝ) :
    ‖overlap S h ψ t‖ ≤ affinity (K.push (husimi h ψ)).toMeasure (S.joint h ψ t) :=
  le_trans (ensemble_bound ψ (S.evolve h t ψ)
    (Packet.isometry h _ (Packet.norm_gaussian h)))
    (affinity_map _ _ K.continuous_emb.measurable)

/-- Read remaining lifetime on compactified phase space, reading 0 at infinity. -/
lemma life_bound (S : System E) (μ : ProbabilityMeasure (E × E)) {t : ℝ} (ht : 0 < t) :
    affinity (K.push μ).toMeasure (S.classical t μ) ≤
      affinity (life S μ) ((life S μ).map (· - ENNReal.ofReal t)) := by
  let r := Function.extend K.emb (S.vf.life .future) (fun _ => 0)
  have hm : Measurable r :=
    K.isOpenEmbedding_emb.measurableEmbedding.measurable_extend
      (S.vf.measurable_life _) measurable_const
  have he z : r (K.emb z) = S.vf.life .future z :=
    K.isOpenEmbedding_emb.injective.extend_apply ..
  have he' : r ∘ S.F t = (· - ENNReal.ofReal t) ∘ S.vf.life .future := by
    funext z
    simp only [Function.comp_apply]
    by_cases h : t ∈ S.vf.times z
    · rw [S.F_of_mem h, he]
      exact S.vf.life_flow_of_nonneg ht.le h
    · have hs : r K.star = 0 := Function.extend_apply' _ _ _
        (not_exists.mpr K.emb_ne_star)
      rw [S.F_of_notMem h, hs]
      exact (tsub_eq_zero_of_le (le_of_not_gt
        (mt (S.vf.time_mem_times .future ht.le).mpr h))).symm
  refine (affinity_map _ _ hm).trans_eq ?_
  rw [K.push, S.classical_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hm K.continuous_emb.measurable, Measure.map_map hm (S.measurable_F t),
    he', show r ∘ K.emb = _ from funext he, life,
    Measure.map_map (measurable_sub_const _) (S.vf.measurable_life _)]

variable {μ : ProbabilityMeasure (E × E)}

local instance : IsProbabilityMeasure (life S μ) := by
  unfold life
  infer_instance

omit [BorelSpace E] in
lemma safe.good (hs : safe S μ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t := by
  rw [System.good, ite_eq_right ht.not_gt]
  refine hs.mono fun z hz => ?_
  rcases hz.2 with h | h
  · exact Or.inl (S.vf.life_top_iff.mp h t ht.le)
  · exact Or.inr h

lemma safe.pos (hs : safe S μ) : ∀ᵐ x ∂life S μ, 0 < x :=
  (ae_map_iff (S.vf.measurable_life _).aemeasurable measurableSet_Ioi).mpr
    (hs.mono fun _ hz => S.vf.life_pos _ hz.1)

omit [BorelSpace E] in
lemma explosive.safe (he : explosive S μ) : safe S μ :=
  he.mono fun _ hz => ⟨hz.1, Or.inr hz⟩

/-- For explosive laws, the real lifetime measure needs no restriction. -/
public theorem explosive.finitePart_eq (he : explosive S μ) :
    finitePart (life S μ) =
      μ.toMeasure.map (ENNReal.toReal ∘ S.vf.life .future) := by
  have h : ∀ᵐ x ∂life S μ, x ∈ Iio ⊤ :=
    (ae_map_iff (S.vf.measurable_life _).aemeasurable measurableSet_Iio).mpr
      (he.mono fun _ hz => lt_top_iff_ne_top.mpr hz.2.1)
  rw [finitePart, Measure.restrict_eq_self_of_ae_mem h, life,
    Measure.map_map ENNReal.measurable_toReal (S.vf.measurable_life _)]

lemma explosive.vanish (he : explosive S μ) {T : ℝ≥0∞}
    (hT : ∀ᵐ z ∂μ.toMeasure, S.vf.life .future z = T) {t : ℝ} (ht : 0 < t) :
    affinity (life S μ) ((life S μ).map (· - ENNReal.ofReal t)) ≤ 0 := by
  have hx : ∀ᵐ x ∂life S μ, x = T :=
    (ae_map_iff (S.vf.measurable_life _).aemeasurable (measurableSet_singleton _)).mpr hT
  have hn : T - ENNReal.ofReal t ≠ T := by
    obtain ⟨z, hz, h⟩ := (he.and hT).exists
    rw [← h]
    exact (ENNReal.sub_lt_self hz.2.1 (S.vf.life_pos _ hz.1).ne'
      (ENNReal.ofReal_pos.mpr ht).ne').ne
  have hm := measurable_sub_const (ENNReal.ofReal t)
  have : IsProbabilityMeasure ((life S μ).map (· - ENNReal.ofReal t)) :=
    inferInstance
  refine affinity_le_zero (measurableSet_singleton T) (ae_iff.mp hx) ?_
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  refine measure_mono_null ?_ (ae_iff.mp hx)
  rintro x hx rfl
  exact hn hx

/-! ## Passage to the limit -/

variable {l : Filter ι} [l.NeBot] {h : ι → ℝ} {ψ : ι → State E}

omit [l.NeBot] in
lemma overlap_bdd (t : ℝ) :
    IsBoundedUnder (· ≤ ·) l (fun i => ‖overlap S (h i) (ψ i) t‖) :=
  ⟨1, eventually_map.mpr (.of_forall fun _ => norm_overlap_le ..)⟩

lemma hellinger (hf : S.FiniteTheory) (hi : Initial l h ψ μ) (hs : safe S μ)
    (t : ℝ) (ht : 0 < t) :
    limsup (fun i => ‖overlap S (h i) (ψ i) t‖) l ≤
      affinity (life S μ) ((life S μ).map (· - ENNReal.ofReal t)) :=
  le_trans (limsup_le_affinity ((K.continuous_push.tendsto μ).comp hi.init)
    (hf.tendsto hi (hs.good ht) tendsto_const_nhds).1
    (fun _ => norm_nonneg _) (fun _ => overlap_bound ..))
    (life_bound S μ ht)

variable (hw : ∀ r, 0 < r → WellPosed S.pot r) (hf : S.FiniteTheory) (hi : Initial l h ψ μ)
include hw hf hi

lemma regular (hs : safe S μ) (hD : D S l h ψ ≠ ⊤) :
    ∃ g, Root (finitePart (life S μ)) (D S l h ψ).toReal g := by
  refine root _ hs.pos ENNReal.toReal_nonneg fun t ht =>
    le_trans ?_ (hellinger hf hi hs t ht)
  have hc : Continuous (fun d : ℝ => 1 - (d * t) ^ 2 / 2) := by fun_prop
  refine le_of_tendsto ((hc.tendsto _).mono_left
    (show 𝓝[>] (D S l h ψ).toReal ≤ _ from nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi _)] with d hd
  have hd' : D S l h ψ < ENNReal.ofReal d := (ENNReal.lt_ofReal_iff_toReal_lt hD).mpr hd
  refine le_limsup_of_frequently_le ?_ (overlap_bdd t)
  have hh : ∀ᶠ i in l, 0 < h i := hi.small.eventually self_mem_nhdsWithin
  unfold D at hd'
  refine ((frequently_lt_of_liminf_lt (h := hd')).and_eventually hh).mono fun i ⟨h₁, h₂⟩ => ?_
  exact lower (hw _ h₂) h₂ _ (le_of_lt (lt_of_le_of_lt ENNReal.toReal_nonneg hd)) h₁.le _

/-- All limiting assertions of the theory (not yet attainment). -/
public theorem limit [l.IsCountablyGenerated] : Limit S l h ψ μ where
  hellinger := hellinger hf hi
  window he _ hT := by
    refine window hw (hi.small.eventually self_mem_nhdsWithin) (fun t ht => ?_)
    have hu := (hellinger hf hi he.safe t ht).trans (he.vanish hT ht)
    exact tendsto_order.mpr
      ⟨fun _ hn => .of_forall fun _ => hn.trans_le (norm_nonneg _),
        fun _ hp => eventually_lt_of_limsup_lt (hu.trans_lt hp) (overlap_bdd t)⟩
  regular := regular hw hf hi
  width he a L _ hL hs := by
    by_cases hD : D S l h ψ = ⊤
    · simp [hD]
    obtain ⟨g, hg⟩ := regular hw hf hi he.safe hD
    have hm := (ENNReal.measurable_toReal.comp (S.vf.measurable_life .future)).aemeasurable
      (μ := μ.toMeasure)
    have : IsProbabilityMeasure (finitePart (life S μ)) :=
      by rw [he.finitePart_eq]; infer_instance
    have hs' : ∀ᵐ x ∂finitePart (life S μ), x ∈ Icc a (a + L) := by
      rw [he.finitePart_eq]
      exact (ae_map_iff hm measurableSet_Icc).mpr hs
    obtain ⟨h₁, h₂⟩ := hg.dirichlet ENNReal.toReal_nonneg hL hs'
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hD).mpr h₁, fun e =>
      h₂ (by rw [e, ENNReal.toReal_ofReal (by positivity)])⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

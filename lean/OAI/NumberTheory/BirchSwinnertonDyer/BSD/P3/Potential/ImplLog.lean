module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Weak
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fundamental solution of the Laplacian

Regularize log |z| by (1/2)log(|z|²+ε²) and take limits in integration by
parts against a smooth compactly supported test function.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

namespace Green

private theorem local_log : LocallyIntegrable (fun z : ℂ => log ‖z‖) := by
  have hi : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1)
      (by simp) (by norm_num) (Eventually.of_forall fun z => ?_) (by fun_prop)
    simp [rpow_neg (norm_nonneg z)]
  refine (continuous_norm.locallyIntegrable.add hi).mono measurable_norm.log.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  change |log ‖z‖| ≤ |‖z‖ + ‖z‖⁻¹|
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  rw [abs_of_pos (add_pos hp (inv_pos.mpr hp)), abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos hp, inv_pos.mpr hp]

private noncomputable def K (z : ℂ) := 2 / (‖z‖^2 + 1)^2

private theorem integral_K : (∫ z, K z) = 2 * π := by
  have hr : (∫ t : ℝ in Ioi 0, t * (2 / (t^2 + 1)^2)) = 1 := by
    let g := fun t : ℝ => - (t^2 + 1)⁻¹
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (g := g) (l := 0)]
    · simp [g]
    · unfold g
      fun_prop (disch := positivity)
    · intro t ht
      convert! ((((hasDerivAt_id' t).pow 2).add_const 1).inv (by dsimp; positivity)).neg using 1
      simp only [Pi.pow_apply]
      ring
    · intro t (ht : 0 < t)
      positivity
    · have h : Tendsto (fun t : ℝ => t^2 + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide))
      simpa [g] using h.inv_tendsto_atTop.neg
  unfold K
  rw [integral_fun_norm_addHaar volume (fun t => 2 / (t^2 + 1)^2)]
  simp [smul_eq_mul, hr, measureReal_def, Complex.volume_ball]

open Plane

private noncomputable def L (ε : ℝ) (z : ℂ) := 2⁻¹ * log (‖z‖^2 + ε^2)

private lemma smooth {ε} (he : 0 < ε) : ContDiff ℝ 2 (L ε) := by
  unfold L
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).add contDiff_const).log
    (by intro z; dsimp; positivity))

private lemma lap {ε} (he : 0 < ε) (z) :
    Δ (L ε) z = 2 * ε^2 / (‖z‖^2 + ε^2)^2 := by
  have hd (w : ℂ) := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const (ε^2)
  have hv (v) : D v (L ε) = fun w => ⟪v,w⟫_ℝ / (‖w‖^2 + ε^2) := by
    funext w
    unfold D L
    rw [(((hd w).log (by dsimp; positivity)).const_mul (2:ℝ)⁻¹).fderiv]
    rw [real_inner_comm w]
    simp; ring
  have h2 (v) : D v (D v (L ε)) z =
      (⟪v,v⟫_ℝ * (‖z‖^2 + ε^2) - ⟪v,z⟫_ℝ * (2 * ⟪z,v⟫_ℝ)) /
      (‖z‖^2 + ε^2)^2 := by
    have h := (D_smooth (m := 1) (smooth he).contDiffAt le_rfl v (z := z)).differentiableAt
      one_ne_zero
    refine (h.hasFDerivAt.hasLineDerivAt v).unique ?_
    rw [hv]
    have h1 : HasDerivAt (fun t : ℝ => ⟪v,z+t•v⟫_ℝ) ⟪v,v⟫_ℝ 0 :=
      (innerSL ℝ v).hasFDerivAt.hasLineDerivAt v
    have hh : HasDerivAt (fun t : ℝ => ‖z+t•v‖^2 + ε^2) (2 * ⟪z,v⟫_ℝ) 0 := by
      have hx := (hd z).hasLineDerivAt v
      unfold HasLineDerivAt at hx
      convert! hx using 1
      simp; ring
    unfold HasLineDerivAt
    simpa only [zero_smul, add_zero] using! h1.div hh (by dsimp; positivity)
  rw [lapD (smooth he).contDiffAt, h2, h2, ← add_div]
  congr 1
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem fundamental {φ : ℂ → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, log ‖z‖ * Δ φ z) = 2 * π * φ 0 := by
  have hd2 : ContDiff ℝ 2 φ := hd.of_le (by decide)
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have h0 (z) : L 0 z = log ‖z‖ := by simp [L, log_pow]
  have hae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff]
  have h1 : Tendsto (fun ε => ∫ z, L ε z * Δ φ z) (𝓝[>] 0)
      (𝓝 (∫ z, log ‖z‖ * Δ φ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => |log ‖z‖ * Δ φ z| + |L 1 z * Δ φ z|) ?_ ?_ ?_ ?_
    · filter_upwards [hε] with ε he
      exact ((smooth he).continuous.mul (continuous_laplacian hd2)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
      filter_upwards [hae] with z hz
      have hm {a b} (ha : 0 ≤ a) (hab : a ≤ b) : L a z ≤ L b z := by
        unfold L
        gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ← add_mul, ← h0]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [hm le_rfl he.1.le, neg_abs_le (L 0 z), abs_nonneg (L 1 z)],
        by linarith [hm he.1.le he.2,
          le_abs_self (L 1 z), abs_nonneg (L 0 z)]⟩
    · exact (integrable_test (local_log.locallyIntegrableOn _) hd hc (subset_univ _)).abs.add
        (integrable_test ((smooth zero_lt_one).continuous.locallyIntegrable.locallyIntegrableOn _)
          hd hc (subset_univ _)).abs
    · filter_upwards [hae] with z hz
      have : ContinuousAt (fun ε => L ε z) 0 := by
        unfold L
        fun_prop (disch := positivity)
      rw [← h0]
      exact (this.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  have hK : Integrable K := by
    by_contra hh
    have := integral_K
    rw [integral_undef hh] at this
    exact two_pi_pos.ne this
  have h2 : Tendsto (fun ε : ℝ => ∫ z, K z * φ (ε • z)) (𝓝[>] 0) (𝓝 (2 * π * φ 0)) := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
    rw [← integral_K, ← integral_mul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖K z‖ * C)
      (Eventually.of_forall fun ε => hK.aestronglyMeasurable.mul
        (hd.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_
      (hK.norm.mul_const _) (Eventually.of_forall fun z => ?_)
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun z => by
        rw [norm_mul]
        gcongr
        exact hC _
    · refine Tendsto.const_mul _ (hd.continuous.continuousAt.tendsto.comp ?_)
      have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using t.smul_const z
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hε] with ε he
  rw [parts_lap (fun _ _ => (smooth he).contDiffAt) hd2 hc]
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z => Δ (L ε) z * φ z) ε
    (hR := he.le)
  rw [Complex.finrank_real_complex, smul_eq_mul, ← div_eq_inv_mul,
    eq_div_iff (by positivity)] at h
  rw [← h, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [lap he, norm_smul, Real.norm_of_nonneg he.le]
  unfold K
  field_simp

private theorem shift (a : ℂ) {φ : ℂ → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, log ‖z-a‖ * Δ φ z) = 2 * π * φ a := by
  let g := fun z => z + a
  have he (z) : Δ (φ ∘ g) z = Δ φ (g z) := by
    have ha : AnalyticAt ℂ g z := by unfold g; fun_prop
    rw [lap_comp (hd.of_le (by decide)).contDiffAt ha]
    simp [g]
  rw [← integral_add_right_eq_self _ a]
  simp_rw [add_sub_cancel_right]
  have h : HasCompactSupport (φ ∘ g) := hc.comp_homeomorph (Homeomorph.addRight a)
  simpa only [he, comp_apply, g, zero_add] using
    fundamental (hd.comp (by unfold g; fun_prop)) h

private theorem prod_int {s t : Set ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hs : IsCompact s) (hμ : μ sᶜ = 0) (ht : IsCompact t) :
    Integrable (fun p => log ‖p.1 - p.2‖) ((volume.restrict t).prod μ) := by
  let g := fun p : ℂ × ℂ => (p.1, p.2 - p.1)
  have hg : MeasurePreserving g (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y => y - x)
      (by unfold uncurry; fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_sub_right volume x).map_eq)
  let v := (fun p => p.2 - p.1) '' (s ×ˢ t)
  have hv : IsCompact v := (hs.prod ht).image (by fun_prop)
  let U := s ×ˢ v
  have hU : IsCompact U := hs.prod hv
  have hi : IntegrableOn (fun p => log ‖p.2‖) U (μ.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (local_log.integrableOn_isCompact hv).comp_snd _
  have hj : IntegrableOn (fun p => log ‖p.2 - p.1‖) (g ⁻¹' U) (μ.prod volume) :=
    (hg.restrict_preimage hU.measurableSet).integrable_comp_of_integrable hi
  have hsub : s ×ˢ t ⊆ g ⁻¹' U := fun _ h => ⟨h.1, ⟨_,h,rfl⟩⟩
  have h := hj.mono_set hsub
  have he : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hμ
  rw [IntegrableOn, ← Measure.prod_restrict, he] at h
  exact h.swap

end Green

theorem hasCurvature_integral_log_proof (μ : Measure ℂ) [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    HasCurvature (fun z => ∫ a, log ‖z - a‖ ∂μ) (.ofMeasure μ) ∧
    (∀ᵐ z ∂volume, Integrable (fun a => log ‖z - a‖) μ) := by
  refine ⟨⟨isOpen_univ, ?_, .ofMeasure (fun _ _ _ => measure_lt_top _ _), ?_⟩, ?_⟩
  · exact (locallyIntegrable_iff.mpr
      (fun _ ht => (Green.prod_int hK hμ ht).integral_prod_left)).locallyIntegrableOn _
  · intro φ hd hc _
    let B := volume.restrict (tsupport φ)
    have cd := continuous_laplacian (hd.of_le (by decide))
    have hcc : HasCompactSupport (Δ φ) :=
      hc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset _))
    obtain ⟨C,hC⟩ := hcc.exists_bound_of_continuous cd
    have hi : Integrable (uncurry (fun z a => log ‖z-a‖ * Δ φ z)) (B.prod μ) :=
      (Green.prod_int hK hμ hc).mul_bdd
        (cd.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall (fun _ => hC _))
    have he (f : ℂ → ℝ) : (∫ z, f z * Δ φ z ∂B) = ∫ z, f z * Δ φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => mul_eq_zero_of_right _
        (image_eq_zero_of_notMem_tsupport (fun hw => hz (tsupport_laplacian_subset _ hw))))
    have h := integral_integral_swap hi
    simp_rw [integral_mul_const, he, Green.shift _ hd hc] at h
    rw [h, integral_const_mul, Mass.integral_ofMeasure]
  · have ha (n : ℕ) := (ae_restrict_iff' measurableSet_closedBall).mp
      (Green.prod_int hK hμ (isCompact_closedBall 0 n)).prod_right_ae
    filter_upwards [ae_all_iff.mpr ha] with z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
    exact hz n hn.le

theorem hasCurvature_log_norm_sub_proof (z : ℂ) :
    HasCurvature (fun w => log ‖w - z‖) (.ofMeasure (Measure.dirac z)) := by
  simpa using (hasCurvature_integral_log_proof (K := {z}) (Measure.dirac z)
    isCompact_singleton (by simp)).1

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer

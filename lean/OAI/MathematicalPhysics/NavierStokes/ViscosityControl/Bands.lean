module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Cost
public import OAI.Analysis.Fourier.WeightedSobolev.Heat

/-!
# The heat estimate in the threshold proof (Paper V §5)

For H² (or smoother) data, bound `L²_t L^∞_x` of the heat evolution by the
dyadic size `beta 2`. As in the paper, use exponential heat decay on
a band, via scaled kernel estimates. Reconstruction has no low-frequency
ambiguity by absolutely integrable Fourier synthesis (`Dyadic.hasSum_block`).

We also extract a single band after one unit of frequency-local heat time
by applying the same estimate in reverse, useful on the Duhamel term.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.SequenceSpaces OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

open _root_.MeasureTheory Spectrum
open scoped Real FourierTransform ContDiff

theorem continuous_speed {w : Weight} (f : HartleySpace w R3) :
    ContinuousOn (fun t => ‖(HartleySpace.heat t f).toBoundedContinuous‖) (Set.Ici 0) :=
  (HartleySpace.toBoundedContinuous.continuous.comp_continuousOn
    (HartleySpace.continuousOn_heat_const f)).norm

namespace Dyadic

/-! ## Smooth families on a fixed annulus -/

/-- A smooth family with common compact support has bounded kernel masses
on a compact parameter set. -/
private theorem mass_bound (S : ℝ → SchwartzMap R3 ℂ)
    (hs : ContDiff ℝ ∞ (fun p : ℝ × R3 => S p.1 p.2))
    {K} (hK : IsCompact K) (h : ∀ y, Function.support (S y) ⊆ K) :
    ∃ C : ℝ, ∀ y ∈ Icc 0 1, kernelMass (S y) ≤ C := by
  let F := fun p : ℝ × R3 => S p.1 p.2
  change ContDiff ℝ ∞ F at hs
  have hb : Bornology.IsVonNBounded ℂ (S '' Icc 0 1) := by
    rw [(schwartz_withSeminorms ℂ _ _).image_isVonNBounded_iff_seminorm_bounded]
    rintro ⟨k, n⟩
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top (α := ℕ∞) (a := n)
    let L := ContinuousLinearMap.inr ℝ ℝ R3
    obtain ⟨C, hc⟩ := ((isCompact_Icc (a := 0) (b := 1)).prod hK).bddAbove_image
      (((continuous_snd.norm.pow k).mul
        ((hs.continuous_iteratedFDeriv hn).norm.mul_const (∏ _ : Fin n, ‖L‖))).continuousOn)
    refine ⟨max 0 C + 1, by positivity, fun y hy => lt_of_le_of_lt ?_ (lt_add_one _)⟩
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    refine SchwartzMap.seminorm_le_bound _ _ _ _ (le_max_left ..) (fun ξ => ?_)
    by_cases hx : ξ ∈ K
    · have e z : (y, (0 : R3)) + L z = (y, z) := by ext <;> simp [L]
      have ee : (S y : R3 → ℂ) = (fun p => F ((y, 0) + p)) ∘ L := by
        ext z; simp only [Function.comp_apply, e]; rfl
      rw [ee, L.iteratedFDeriv_comp_right (n := ∞) ?_ ξ hn,
        iteratedFDeriv_comp_add_left, e]
      · refine (mul_le_mul_of_nonneg_left
          ((iteratedFDeriv ℝ n F (y, ξ)).norm_compContinuousLinearMap_le (fun _ => L))
          (by positivity)).trans ?_
        exact (hc ⟨(y, ξ), ⟨hy, hx⟩, rfl⟩).trans (le_max_right ..)
      · exact hs.comp (contDiff_const.add contDiff_id)
    · have hs := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n).trans
        (closure_minimal (h y) hK.isClosed)
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs ξ) hx), norm_zero, mul_zero]
      exact le_max_left ..
  have H := hb.image ((SchwartzMap.toLpCLM ℂ ℂ 1 volume).comp
    (FourierTransform.fourierInvCLM ℂ (SchwartzMap R3 ℂ)))
  rw [image_image, NormedSpace.image_isVonNBounded_iff] at H
  obtain ⟨C, hc⟩ := H
  exact ⟨C, fun y hy => (SchwartzMap.norm_toLp_one.symm).trans_le (hc y hy)⟩

variable (χ : Dyadic)

/-- After factoring exponential decay and rescaling, the band heat kernels
have uniformly bounded mass. Use compactification of the heat time
parameter: the family extends smoothly. We also allow short negative times. -/
private theorem symbol_bound :
    ∃ κ > 0, ∃ C > 0, ∀ t ≥ -1, ∃ S : SchwartzMap R3 ℂ, kernelMass S ≤ C ∧
      ∀ ξ, χ.symbol ξ ≠ 0 → (Real.exp (-κ * t)) • S ξ = (heatSymbol t ξ : ℂ) := by
  obtain ⟨a, b, ha, h⟩ := χ.annular
  let lo : ContDiffBump (0 : R3) := ⟨a / 2, a, by positivity, by linarith⟩
  let hi : ContDiffBump (0 : R3) := ⟨max 1 b, max 1 b + 1, by positivity, by simp⟩
  let κ := (2 * π * (a / 2)) ^ 2
  have hk : 0 < κ := by unfold κ; positivity
  -- Modified square frequency, positive everywhere and agreeing
  -- with the exponent cost (less κ) on the band.
  let q ξ := (2 * π * ‖ξ‖) ^ 2 - κ + 2 * κ * lo ξ
  have hq ξ : 0 < q ξ := by
    rcases le_or_gt ‖ξ‖ (a / 2) with hx | hx
    · unfold q
      rw [lo.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx)]
      linarith [sq_nonneg (2 * π * ‖ξ‖)]
    · refine add_pos_of_pos_of_nonneg (sub_pos.mpr ?_)
        (mul_nonneg (by positivity) lo.nonneg)
      unfold κ; gcongr
  have hq' : ContDiff ℝ ∞ q := by
    unfold q; simp only [mul_pow]
    exact ((contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))).sub contDiff_const).add
      (contDiff_const.mul lo.contDiff)
  -- Compactify t by y = (t + 2)⁻¹; exp(-q t) then extends
  -- smoothly using the standard function exp(-1 / x).
  let F (y : ℝ) (ξ : R3) : ℂ :=
    (↑(hi ξ * Real.exp (2 * q ξ) * expNegInvGlue (y / q ξ)) : ℂ)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × R3 => F p.1 p.2) :=
    Complex.ofRealCLM.contDiff.comp (((hi.contDiff.comp contDiff_snd).mul
      (contDiff_const.mul (hq'.comp contDiff_snd)).exp).mul
      (expNegInvGlue.contDiff.comp
        (contDiff_fst.div (hq'.comp contDiff_snd) (fun _ => (hq _).ne'))))
  have hc y : Function.support (F y) ⊆ tsupport hi :=
    fun ξ h => subset_closure (fun e => h (by simp [F, e]))
  let S y : SchwartzMap R3 ℂ :=
    (HasCompactSupport.of_support_subset_isCompact hi.hasCompactSupport (hc y)).toSchwartzMap
      (hs.comp (f := fun z : R3 => (y, z)) (contDiff_const.prodMk contDiff_id))
  obtain ⟨C, hC⟩ := mass_bound S hs hi.hasCompactSupport hc
  refine ⟨κ, hk, max 1 C, by positivity, fun t ht => ?_⟩
  have ht' : 0 < t + 2 := by linarith
  let y := (t + 2)⁻¹
  have hy : y ∈ Icc 0 1 := ⟨(by unfold y; positivity), inv_le_one_of_one_le₀ (by linarith)⟩
  refine ⟨S y, (hC y hy).trans (le_max_right ..), fun ξ hx => ?_⟩
  obtain ⟨ha, hb⟩ := h ξ hx
  have hi : hi ξ = 1 := hi.one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, hi] using hb.trans (le_max_right 1 _))
  have lo : lo ξ = 0 := lo.zero_of_le_dist (by simpa using ha)
  change _ • F y ξ = _
  unfold F
  rw [Complex.real_smul, ← Complex.ofReal_mul, hi, one_mul,
    expNegInvGlue, ite_eq_right (div_pos (inv_pos.mpr ht') (hq ξ)).not_ge,
    inv_div, div_eq_mul_inv _ y, inv_inv, ← Real.exp_add, ← Real.exp_add, heatSymbol]
  unfold q; rw [lo]
  ring_nf

variable {w : Weight} (hw : 2 ≤ w.order)
include hw

/-- Heat estimate on a band, also allowing backwards heat flow by
a band unit. -/
theorem comparison :
    ∃ κ > 0, ∃ C > 0, ∀ (j : ℤ) (t : ℝ), -1 ≤ t * dyadicScale j ^ 2 →
      ∀ f g : HartleySpace w R3,
        (∀ᵐ ξ ∂volume, g.hartleyTransform ξ = heatSymbol t ξ • f.hartleyTransform ξ) →
        χ.band g j ≤ C * Real.exp (-κ * (t * dyadicScale j ^ 2)) * χ.band f j := by
  obtain ⟨κ, hk, C, hc, h⟩ := χ.symbol_bound
  refine ⟨κ, hk, C, hc, fun j t ht f g he => χ.band_le _ _ (fun x => ?_)⟩
  obtain ⟨S, hs, hS⟩ := h _ ht
  let M := Real.exp (-κ * (t * dyadicScale j ^ 2))
  let F := cut χ.schwartz (dyadicScale (-j)) (freq f)
  rw [block_eq χ hw]
  have hfg : cut χ.schwartz (dyadicScale (-j)) (freq g) =ᵐ[volume]
      fun ξ => (M : ℂ) • cut S (dyadicScale (-j)) F ξ := by
    filter_upwards [freq_multiplier _ (HartleySpace.Diffusion.neg t) he] with ξ hξ
    rw [cut, hξ, smul_comm, cut, smul_smul (M : ℂ)]
    change _ • F ξ = _ • F ξ
    by_cases hz : χ.symbol (dyadicScale (-j) • ξ) = 0
    · have : F ξ = 0 := by
        change χ.symbol _ • _ = _
        rw [hz, zero_smul]
      simp [this]
    · rw [← Complex.real_smul, hS _ hz, HartleySpace.Diffusion.scale (dyadicScale_pos _).le,
        dyadicScale_neg, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (dyadicScale_pos j).ne')]
  rw [synth_congr hfg, synth_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hF y : ‖synth F y‖ ≤ dyadicScale j * χ.band f j := by
    rw [show synth F y = _ from (block_eq χ hw ..).symm]
    exact χ.block_le_band hw ..
  refine (mul_le_mul_of_nonneg_left
    (norm_synth_cut S _ (integrable_cut _ _ (integrable_freq hw f)) hF x) (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (mul_nonneg (dyadicScale_pos _).le (χ.band_nonneg ..)))
    (Real.exp_pos _).le).trans_eq ?_
  ring

/-- Extract a band after a band unit of heat time. -/
theorem band_le_heat :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HartleySpace w R3) (j : ℤ),
      χ.band f j ≤ C * (dyadicScale (-j) *
        ‖(HartleySpace.heat ((dyadicScale (-j)) ^ 2) f).toBoundedContinuous‖) := by
  obtain ⟨κ, _, C, hc, h⟩ := χ.comparison hw
  have := kernelMass_nonneg χ.schwartz
  refine ⟨C * Real.exp κ * kernelMass χ.schwartz + 1, by positivity, fun f j => ?_⟩
  let t := dyadicScale (-j) ^ 2
  have e : -t * dyadicScale j ^ 2 = -1 := by
    unfold t
    rw [dyadicScale_neg, neg_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (dyadicScale_pos j).ne')]
  let g := HartleySpace.heat t f
  have hg : ∀ᵐ ξ ∂volume, f.hartleyTransform ξ = heatSymbol (-t) ξ • g.hartleyTransform ξ := by
    filter_upwards [(f.hasHart.heat (show 0 ≤ t from sq_nonneg _)).ae] with ξ he
    unfold g
    rw [he, smul_smul, ← HartleySpace.Diffusion.add, neg_add_cancel, HartleySpace.Diffusion.unit, one_smul]
  have hu : χ.band g j ≤ kernelMass χ.schwartz * (dyadicScale (-j) * ‖g.toBoundedContinuous‖) := by
    refine χ.band_le _ _ (fun x => ?_)
    rw [mul_left_comm (dyadicScale j), dyadicScale_neg, mul_inv_cancel_left₀ (dyadicScale_pos _).ne']
    exact χ.block_le_sup hw _ (HartleySpace.norm_apply_le hw g) x
  refine (h j _ e.ge g f hg).trans ?_
  rw [e, mul_neg_one, neg_neg]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (dyadicScale_pos _).le (norm_nonneg _))

/-! ## Summing the bands -/

omit hw
open Finset

variable {κ T : ℝ}

def profile (κ : ℝ) (j : ℤ) (t : ℝ) := dyadicScale j * Real.exp (-κ * (t * dyadicScale j ^ 2))

theorem profile_nonneg (κ : ℝ) (j : ℤ) (t : ℝ) : 0 ≤ profile κ j t :=
  mul_nonneg (dyadicScale_pos _).le (Real.exp_pos _).le

@[fun_prop] theorem profile_continuous (κ : ℝ) (j : ℤ) : Continuous (profile κ j) := by
  unfold profile
  fun_prop

/-- Integrated cross term. -/
theorem mixed_profile (i j : ℤ) :
    κ * ∫ t in 0..T, profile κ i t * profile κ j t ≤ decay (i - j) := by
  wlog hij : i ≤ j generalizing i j
  · simp_rw [mul_comm (profile κ i _) _, decay_sub_comm i]
    exact this _ _ (le_of_not_ge hij)
  have hi := dyadicScale_pos i
  have hj := dyadicScale_pos j
  let D := dyadicScale i ^ 2 + dyadicScale j ^ 2
  let R := dyadicScale i * dyadicScale j / D
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  let F t := R * -Real.exp (-κ * (t * D))
  have hd t : HasDerivAt F (κ * (profile κ i t * profile κ j t)) t := by
    convert! ((((hasDerivAt_id' t).mul_const _).const_mul _).exp.neg.const_mul _) using 1
    unfold profile R
    rw [mul_mul_mul_comm (dyadicScale i), ← Real.exp_add, ← mul_add, ← mul_add]
    field_simp
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
  unfold F
  rw [zero_mul, mul_zero, Real.exp_zero, mul_neg_one, sub_neg_eq_add, decay_sub hij]
  refine (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hR
    (neg_nonpos.mpr (Real.exp_pos _).le))).trans
    ((div_le_div_iff₀ hD hj).mpr ?_)
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hi.le

theorem integrated_profile {b : ℤ → ℝ} {B : ℝ} (hb : Lorentz.HasStrongBound b B)
    (T : ℝ) (s : Finset ℤ) :
    κ * ∫ t in 0..T, (∑ j ∈ s, profile κ j t * b j) ^ 2 ≤ mass * B ^ 2 := by
  simp only [sq, sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  swap
  · intros; exact Continuous.intervalIntegrable (by fun_prop) ..
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, decay (i - j) * (b i * b j) := by
      refine sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum, mul_sum]
      swap
      · intros; exact Continuous.intervalIntegrable (by fun_prop) ..
      refine sum_le_sum fun j _ => ?_
      simp_rw [mul_mul_mul_comm (profile κ i _) (b i)]
      rw [intervalIntegral.integral_mul_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mixed_profile ..) (mul_nonneg (hb.nonneg _) (hb.nonneg _))
    _ ≤ mass * (∑ j ∈ s, b j ^ 2) := by
      have h : ∑ i ∈ s, ∑ j ∈ s, decay (i - j) * b i ^ 2 ≤ mass * ∑ i ∈ s, b i ^ 2 := by
        simp_rw [← sum_mul]
        rw [mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (sum_decay s sub_right_injective) (sq_nonneg _)
      have h' : ∑ i ∈ s, ∑ j ∈ s, decay (i - j) * b j ^ 2 ≤ mass * ∑ i ∈ s, b i ^ 2 := by
        rw [sum_comm]
        convert h using 3
        rename_i i _
        simp_rw [decay_sub_comm _ i]
      rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num), two_mul (mass * _)]
      refine le_trans ?_ (add_le_add h h')
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have := decay_pos (i - j)
      linear_combination decay (i - j) * sq_nonneg (b i - b j)
    _ ≤ _ := by
      rw [← sq]
      exact mul_le_mul_of_nonneg_left (hb.sum_sq s) mass_pos.le

include hw
open scoped Topology

/-- Paper V §5: the ℓ² endpoint controls L² in time of uniform heat speed. -/
theorem heat_estimate :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : HartleySpace w R3) {T : ℝ}, 0 ≤ T →
      ∫ t in 0..T, ‖(HartleySpace.heat t f).toBoundedContinuous‖ ^ 2 ≤
        A * χ.besovLorentzQuasinorm 2 f ^ 2 := by
  obtain ⟨κ, hk, C, hc, cmp⟩ := χ.comparison hw
  have := mass_pos
  refine ⟨C ^ 2 * (mass / κ), by positivity, ?_⟩
  intro f T hT
  let u t := ‖(HartleySpace.heat t f).toBoundedContinuous‖
  let v (s : Finset ℤ) t := C * ∑ j ∈ s, profile κ j t * χ.band f j
  have hu : ContinuousOn u (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (continuous_speed f).mono Icc_subset_Ici_self
  have hv s : Continuous (v s) := by unfold v; fun_prop
  -- At each time, finite sums majorize the speed up to arbitrarily
  -- small error.
  have lim t (ht : 0 ≤ t) : Tendsto (fun s => min (u t) (v s t)) atTop (𝓝 (u t)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun _ h => .of_forall fun _ =>
      (min_le_left ..).trans_lt h⟩
    obtain ⟨x, hx⟩ : ∃ x, a < ‖ofRealVec ℂ (HartleySpace.heat t f x)‖ := by
      by_contra! h
      refine ha.not_ge (BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_)
      rw [HartleySpace.toBoundedContinuous_apply hw, ← norm_ofRealVec (𝕜 := ℂ)]
      exact h x
    filter_upwards [(χ.hasSum_block hw (HartleySpace.heat t f) x).norm.eventually (lt_mem_nhds hx)]
      with s hs
    refine lt_min ha (hs.trans_le ?_)
    unfold v
    rw [mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun j _ => (χ.block_le_band hw ..).trans ?_)
    have hd := cmp j t ((neg_nonpos.mpr zero_le_one).trans (by positivity)) _ _
      (f.hasHart.heat ht).ae
    exact (mul_le_mul_of_nonneg_left hd (dyadicScale_pos j).le).trans_eq (by unfold profile; ring)
  have nn s t : 0 ≤ min (u t) (v s t) :=
    le_min (norm_nonneg _) (mul_nonneg hc.le (sum_nonneg fun _ _ =>
      mul_nonneg (profile_nonneg ..) (χ.band_nonneg ..)))
  have cont s := (hu.inf (hv s).continuousOn).pow 2
  have h : Tendsto (fun s => ∫ t in 0..T, min (u t) (v s t) ^ 2) atTop
      (𝓝 (∫ t in 0..T, u t ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => u t ^ 2)
      (.of_forall fun s => ((cont s).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (.of_forall fun s => .of_forall fun t _ => ?_) (hu.pow 2).intervalIntegrable
      (.of_forall fun t ht => (lim t (by rw [uIoc_of_le hT] at ht; exact ht.1.le)).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (nn _ _) (min_le_left ..) _
  refine le_of_tendsto h (.of_forall fun s => ?_)
  refine (intervalIntegral.integral_mono_on hT (cont s).intervalIntegrable
    ((hv s).pow 2 |>.intervalIntegrable ..) (fun t _ =>
      pow_le_pow_left₀ (nn _ _) (min_le_right ..) _)).trans ?_
  change ∫ t in 0..T, v s t ^ 2 ≤ _
  simp_rw [v, mul_pow C, intervalIntegral.integral_const_mul]
  rw [mul_assoc (C ^ 2), div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hk).mpr (integrated_profile (χ.hasStrongBound_besovLorentzQuasinorm hw f) T s)) (sq_nonneg _)

end Dyadic

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl

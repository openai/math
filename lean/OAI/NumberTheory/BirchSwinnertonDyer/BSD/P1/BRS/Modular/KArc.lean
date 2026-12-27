module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The BRS arc integral: estimates, symmetry and the crossed-pole residue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Modular

open Complex Filter Topology Set

open MeasureTheory
open scoped Real

variable (M : Modular) {z s t : ℂ} {x : ℝ}
include M

private theorem phi_u_bound (hs : s ∈ strip) :
    ∃ P : ℝ, 0 < P ∧ ∀ t ∈ band, ‖phi s (u t)‖ ≤ P := by
  obtain ⟨P, hp, h⟩ := phi_bound isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨P, hp, fun _ ht => h _ rfl _ (M.u_region ht).one⟩

private theorem phi_u_analytic (ht : t ∈ band) :
    AnalyticAt ℂ (fun t => phi s (u t)) t :=
  (analyticAt_phi s (M.u_region ht).im).comp (M.u_analytic ht)

private theorem den_analytic (ht : t ∈ band) : AnalyticAt ℂ (den z) t :=
  have hu := (M.u_region ht).im
  analyticAt_const.sub (analyticAt_const.mul
    (((M.j_analytic hu).comp (M.u_analytic ht)).inv (M.j_ne hu)))

private theorem arc_hol (hs : s ∈ strip) (hz : Region z)
    (hx : x ∈ Icc (-(1/2)) 0) (hg : x ≠ (tau z).re) :
    HolomorphicIntegralAt volume (fun w (y : ℝ) => diff s w (x + I * y)) z := by
  let v (y : ℝ) : ℂ := x + I * y
  have vr y : (v y).re = x := by simp [v]
  have vb y : v y ∈ band := by simpa only [band, _root_.Set.mem_ofPred_eq, vr]
  obtain ⟨C, hc, sep⟩ := M.separated (abs_pos.mpr (sub_ne_zero.mpr hg))
  obtain ⟨T, ht, tp⟩ := M.taper
  -- The denominator remains separated from zero near z.
  let d := (1 / C) / 2
  have hd : 0 < d := by unfold d; positivity
  have separate : ∀ᶠ w in 𝓝 z, ∀ y, d ≤ ‖den w (v y)‖ := by
    have h : ContinuousAt (fun w => ‖j w - j z‖ * T) z :=
      (((M.j_analytic hz.im).continuousAt.sub continuousAt_const).norm.mul continuousAt_const)
    filter_upwards [h.eventually (ge_mem_nhds (a := d) (by simpa))] with w hw y
    have hl : 1 / C ≤ ‖den z (v y)‖ := by
      rw [div_le_iff₀' hc]
      exact (sep _ hz _ (vb y) (by rw [vr])).1
    have hu : ‖den z (v y)‖ - ‖den w (v y)‖ ≤ d := by
      apply (norm_sub_norm_le ..).trans
      unfold den
      rw [sub_sub_sub_cancel_left, ← sub_mul, norm_mul]
      refine le_trans ?_ hw
      gcongr
      exact (tp _ (vb y)).2.trans (mul_le_of_le_one_right ht.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
    unfold d at *
    linarith
  obtain ⟨P, hp, ph⟩ := M.phi_u_bound hs
  let B := ‖base z‖ + 1
  let U := {w : ℂ | 0 < w.im ∧ ‖base w‖ ≤ B ∧ ∀ y, d ≤ ‖den w (v y)‖}
  have ne {w} (hw : w ∈ U) (y) : den w (v y) ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hw.2.2 y))
  refine ⟨U, ?_, ?_, ?_, (fun y => B * (T * rexp (-|y|)) / d * P), ?_, ?_⟩
  · exact (eventually_upper hz.im).and
      (((M.base_analytic hz.im).continuousAt.norm.eventually
        (ge_mem_nhds (lt_add_one _))).and separate)
  · intro w hw
    apply Continuous.aestronglyMeasurable
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h : AnalyticAt ℂ (diff s w) (v y) :=
      ((analyticAt_const.mul (M.density_analytic (vb y))).div
        (M.den_analytic (vb y)) (ne hw y)).mul (M.phi_u_analytic (vb y))
    exact h.continuousAt.comp (show ContinuousAt v y by unfold v; fun_prop)
  · exact .of_forall fun y w hw => (((M.base_analytic hw.1).mul analyticAt_const).div
      (analyticAt_const.sub ((M.j_analytic hw.1).mul analyticAt_const)) (ne hw y)).mul
        analyticAt_const
  · apply Integrable.mul_const
    apply Integrable.div_const
    apply Integrable.const_mul
    apply Integrable.const_mul
    simpa using integrable_exp_neg_abs zero_lt_one
  · refine .of_forall fun y w hw => ?_
    simp only [diff, form, norm_mul, norm_div]
    gcongr
    · exact hw.2.1
    · simpa [v] using (tp _ (vb y)).1
    · exact hw.2.2 y
    · exact ph _ (vb y)

theorem arc_analytic (hs : s ∈ strip) (hz : Region z)
    (hx : x ∈ Icc (-(1/2)) 0) (hg : x ≠ (tau z).re) :
    AnalyticAt ℂ (fun w => arc s w x) z :=
  analyticAt_const.mul (M.arc_hol hs hz hx hg).analyticAt

theorem integrable_diff (hs : s ∈ strip) (hz : Region z) (hn : 1 < ‖z‖) :
    Integrable (fun y : ℝ => diff s z (I * y)) := by
  simpa using (M.arc_hol hs hz (by norm_num) (((M.tau_neg hz.im).mpr hn).ne')).integrable

theorem arc_bound {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ strip)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ z, Region z → ∀ x ∈ Icc (-(1/2)) 0,
      ε ≤ |x - (tau z).re| → ‖arc s z x‖ ≤ C := by
  obtain ⟨P, hp, ph⟩ := phi_bound hK hs
  obtain ⟨S, hS, sep⟩ := M.separated he
  refine ⟨(1/2) * (S * (2+2) * P), by positivity, fun s hs z hz x hx he => ?_⟩
  unfold arc
  rw [norm_mul, norm_div, norm_I, norm_ofNat]
  gcongr
  -- In the cusp this majorant already contains both the prefactor
  -- and the decay in logarithmic distance, on both ends.
  let E (y : ℝ) := rexp (-|y|)
  let a := |(tau z).im|
  have ig : Integrable E := by simpa [E] using integrable_exp_neg_abs zero_lt_one
  have eq : (∫ y, E y) = 2 := by simpa [E] using integral_exp_neg_abs zero_lt_one
  refine (norm_integral_le_of_norm_le ((((ig.comp_sub_right a).add
    (ig.comp_sub_right (-a))).const_mul S).mul_const P) ?_).trans ?_
  · refine .of_forall fun y => ?_
    let t : ℂ := x + I * y
    have ht : t ∈ band := by simpa [band, t] using hx
    have b := (sep _ hz _ ht (by simpa [t])).2
    rw [diff, norm_mul]
    refine (mul_le_mul b (ph _ hs _ (M.u_region ht).one) (by positivity)
      (by positivity)).trans ?_
    gcongr
    rw [show t.im = y by simp [t]]
    change rexp (-abs (|y| - a)) ≤ E (y - a) + E (y - -a)
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, show -y - a = -(y - -a) by ring, abs_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · simp only [Pi.add_apply]
    rw [integral_mul_const, integral_const_mul,
      integral_add (ig.comp_sub_right a) (ig.comp_sub_right (-a)),
      integral_sub_right_eq_self, integral_sub_right_eq_self, eq]

theorem arc_periodic (s : ℂ) (x : ℝ) : Function.Periodic (fun z => arc s z x) 2 := by
  intro z
  simp only [arc, diff, form, den, M.base_periodic z, M.j_periodic z]

theorem arc_S (s : ℂ) (hz : 0 < z.im) (x : ℝ) :
    phi 1 z * arc s (S z) x = -arc s z x := by
  rw [arc, arc, mul_left_comm, ← integral_const_mul, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [diff, form, den, M.j_S hz]
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, M.base_S hz]
  ring

private theorem horizontal (hs : s ∈ strip) (z : ℂ) (ε : ℝ) (he : 0 < ε) :
    ∃ Y : ℝ, ∀ t ∈ band, Y ≤ |t.im| → ‖diff s z t‖ ≤ ε := by
  obtain ⟨P, hp, ph⟩ := M.phi_u_bound hs
  obtain ⟨T, ht, tp⟩ := M.taper
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul T
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (((h.const_mul ‖j z‖).eventually (ge_mem_nhds (a := 1/2) (by norm_num))).and
      ((((h.const_mul ‖base z‖).div_const (1/2)).mul_const P).eventually
        (ge_mem_nhds (a := ε) (by simpa))))
  refine ⟨Y, fun t hb hy => ?_⟩
  obtain ⟨a, b⟩ := hY _ hy
  have h1 : ‖j z * (j (u t))⁻¹‖ ≤ 1/2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (tp _ hb).2 (norm_nonneg _)).trans a
  have h2 : 1/2 ≤ ‖den z t‖ := by
    apply le_trans _ (norm_sub_norm_le ..)
    rw [norm_one]
    linarith
  simp only [diff, form, norm_mul, norm_div]
  refine le_trans ?_ b
  gcongr
  · exact (tp _ hb).1
  · exact ph _ hb

private theorem residue (hz : Region z)
    (ha : (tau z).re ∈ Ioo (-(1/2)) 0)
    {b : ℝ} (hb : (tau z).im ∈ Ioo (-b) b) :
    rectIntegral (-(1/2)) 0 (-b) b (diff s z) = 2 * phi s z := by
  let g := dslope (den z) (tau z)
  let f t := base z * density t * phi s (u t) / g t
  have hn := (M.tau_neg hz.im).mp ha.2
  have hbnd : band ∈ 𝓝 (tau z) :=
    continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds ha.1 ha.2)
  have hτ := mem_of_mem_nhds hbnd
  obtain ⟨hu, hd, hne⟩ := M.den_deriv hz hn hτ
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have gτ : g (tau z) = π * I * (base z * density (tau z)) := by
    unfold g
    rw [dslope_same, hd.deriv, mul_assoc (↑π * I)]
  have gg t : g t * (t - tau z) = den z t := by
    rw [mul_comm, ← smul_eq_mul, sub_smul_dslope, (M.den_zero hz hn hτ).mpr rfl, sub_zero]
  have gn {t} (ht : t ∈ band) : g t ≠ 0 := by
    intro h
    have : t = tau z := (M.den_zero hz hn ht).mp (by rw [← gg, h, zero_mul])
    rw [this, gτ] at h
    exact mul_ne_zero hpi hne h
  have dg : DifferentiableOn ℂ g band :=
    (differentiableOn_dslope hbnd).mpr fun _ ht =>
      (M.den_analytic ht).differentiableAt.differentiableWithinAt
  have df : DifferentiableOn ℂ f band := fun t ht =>
    (((analyticAt_const.mul (M.density_analytic ht)).mul (M.phi_u_analytic ht)).differentiableAt
      |>.differentiableWithinAt).div (dg t ht) (gn ht)
  have split : diff s z = fun t => f t / (t - tau z) := by
    funext t
    unfold f diff form
    rw [div_div, gg, div_mul_eq_mul_div]
  rw [split, rectIntegral_cauchy ha hb (df.mono fun _ ht => ht.1)]
  unfold f
  rw [← mul_div_assoc, div_eq_iff (gn hτ), gτ, hu]
  ring

theorem deform (hs : s ∈ strip) (hz : Region z) (ha : (tau z).re ∈ Ioo (-(1/2)) 0) :
    arc s z 0 = phi s z + arc s z (-(1/2)) := by
  have h := tendsto_rectIntegral
    (M.arc_hol hs hz (by norm_num) ha.1.ne).integrable
    (M.arc_hol hs hz (by norm_num) ha.2.ne').integrable
    (fun ε he => by
      obtain ⟨Y, hw⟩ := M.horizontal hs z ε he
      rw [uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 0)]
      exact ⟨Y, fun x hx y hy => hw _ (by simpa [band] using hx) (by simpa)⟩)
  have h' : Tendsto (fun t => rectIntegral (-(1/2)) 0 (-t) t (diff s z)) atTop
      (𝓝 (2 * phi s z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |(tau z).im|] with b hb
    exact (M.residue hz ha (abs_lt.mp hb)).symm
  unfold arc
  linear_combination tendsto_nhds_unique h h' / 2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Modular

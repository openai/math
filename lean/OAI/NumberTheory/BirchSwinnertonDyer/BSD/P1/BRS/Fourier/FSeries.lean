module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.Modular
import Mathlib.NumberTheory.ModularForms.QExpansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp

/-!
# Kernel coefficients and Fourier expansions

For BRS interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace Fourier

open Complex Set Filter MeasureTheory
open scoped Real Topology

variable {z : ℂ}

open ModularBuild

lemma q_add (z w : ℂ) : q (z+w) = q z * q w := by simp [q, mul_add, exp_add]

private structure Series (f : ℂ → ℂ) (a : ℕ → ℂ) (h : ℝ) : Prop where
  coeff : ∀ t, h < t → ∀ n, a n = extract f t n
  series : ∀ z : ℂ, h < z.im → HasSum (fun n => a n * q z ^ n) (f z)

open UpperHalfPlane in
private lemma series_of {f : ℂ → ℂ} {h : ℝ} (hp : Function.Periodic f 2)
    (ha : ∀ z : ℂ, h < z.im → AnalyticAt ℂ f z) (hb : BoundedAtFilter atI f) :
    ∃ a, Series f a h := by
  let d : ℂ := -1 + Complex.I * h
  have hid : d.im = h := by simp [d]
  let F (w : ℍ) := f (d + w)
  have per : Function.Periodic (F ∘ ofComplex) (ofReal 2) := by
    rw [ofReal_ofNat]
    intro z
    rw [Function.comp_apply, Function.comp_apply]
    rcases lt_or_ge 0 z.im with hz|hz
    · rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (by simpa)]
      change f (d + (z + 2)) = f (d + z)
      rw [← add_assoc, hp]
    · rw [ofComplex_apply_of_im_nonpos hz, ofComplex_apply_of_im_nonpos (by simpa)]
  have diff := (UpperHalfPlane.mdifferentiable_iff (f := F)).mpr (by
    have : DifferentiableOn ℂ (fun z : ℂ => f (d+z)) {z : ℂ | 0 < z.im} := by
      intro z (hz : 0 < z.im)
      exact ((ha _ (by simpa [hid])).differentiableAt.comp z
        (differentiableAt_id.const_add d)).differentiableWithinAt
    exact this.congr (fun z hz => by rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]))
  have bdd : IsBoundedAtImInfty F := by
    have hlim : Tendsto (fun w : ℍ => d + w) atImInfty atI := by
      refine tendsto_comap_iff.mpr ?_
      simp only [Function.comp_def, add_im]
      exact tendsto_const_nhds.add_atTop (tendsto_comap (f := UpperHalfPlane.im))
    exact hb.comp_tendsto hlim
  refine ⟨fun n => (q d)⁻¹ ^ n * (qExpansion 2 F).coeff n, ?_, ?_⟩
  · intro t ht n
    rw [qExpansion_coeff_eq_intervalIntegral zero_lt_two per diff bdd n (sub_pos.mpr ht)]
    rw [extract, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    rw [ofReal_ofNat, mul_left_comm, ← intervalIntegral.integral_const_mul]
    have shift (g : ℝ → ℂ) : (∫ u in (0:ℝ)..2, g (u-1)) = ∫ u in (-1:ℝ)..1, g u := by
      rw [intervalIntegral.integral_comp_sub_right]
      norm_num
    rw [← shift]
    congr 1
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    let v : ℂ := u + ofReal (t-h) * Complex.I
    rw [qParam_two]
    change (q d)⁻¹ ^ n * (1 / q v ^ n * f (d+v)) = _
    rw [show ofReal (u-1) + Complex.I * t = d + v by unfold d v; push_cast; ring, q_add d v]
    simp only [one_div, ← inv_pow, mul_inv, mul_pow, mul_assoc]
  · intro z hz
    let w : ℍ := ⟨z - d, by simpa [hid]⟩
    have e : d + w = z := add_sub_cancel _ _
    rw [show f z = F w from (congrArg f e).symm]
    refine (hasSum_qExpansion zero_lt_two per diff bdd w).congr_fun fun n => ?_
    have := q_ne d
    rw [qParam_two, ← e, q_add d w, mul_pow, inv_pow, smul_eq_mul]
    field_simp

private lemma high_fold (hz : 1 < z.im) : Region (fold z) ∧ 1 < ‖fold z‖ := by
  have hn : 1 < ‖fold z‖ := hz.trans_le (im_le_norm (fold z))
  exact ⟨⟨zero_lt_one.trans hz, abs_re_fold z, hn.le⟩, hn⟩

/-- Exact identification of the integrands: `kerCoeff` at
any point of the semicircle is the q-coefficient of `ker`. -/
lemma series_ker {v : ℂ} (hv : 0 < v.im) (hn : ‖v‖ = 1) (hz : 1 < z.im) :
    HasSum (fun n => kerCoeff n v * q z ^ n) (ker z v) := by
  obtain ⟨a, ha⟩ := series_of (f := fun w => ker w v) (h := 1)
    (fun w => by simp only [ker, base_periodic w, j_periodic w]) (by
      intro w hw
      have hw' := zero_lt_one.trans hw
      refine ((analytic_base hw').mul analyticAt_const).div
        (analyticAt_const.sub ((analytic_j hw').mul analyticAt_const)) ?_
      intro h
      have e : j w = j v :=
        (div_eq_one_iff_eq (j_ne hv)).mp
          (by rw [div_eq_mul_inv]; exact (sub_eq_zero.mp h).symm)
      rw [← apply_fold j_periodic w] at e
      obtain ⟨hr, he⟩ := high_fold hw
      obtain ⟨m, hm⟩ := q_mod (j_exterior hr he
        ⟨hv, (abs_re_lt_one hv hn.le).le, hn.ge⟩ e)
      have hi := congrArg im hm
      simp [im_fold] at hi
      rw [hi] at hw
      exact hw.not_ge ((im_le_norm v).trans hn.le))
    (((tendsto_base.mul_const _).div
      ((tendsto_j.mul_const _).const_sub 1) (by simp)).isBigO_one _)
  simpa only [ha.coeff 2 (by norm_num), kerCoeff] using ha.series z hz

/-! Identification of the coefficients of G with the kernel moments. -/

private def line (x : ℝ) : ℂ := x + I * ofReal 2

private lemma line_pos (x : ℝ) : 0 < (line x).im := by simp [line]

private lemma line_high (x : ℝ) : 1 < ‖line x‖ :=
  lt_of_lt_of_le (by norm_num [line]) (im_le_norm _)

private lemma line_region {x : ℝ} (hx : x ∈ Ioc (-1) 1) : Region (line x) :=
  ⟨line_pos x, by simpa [line] using abs_le.mpr ⟨hx.1.le, hx.2⟩, (line_high x).le⟩

private lemma continuous_line : Continuous line := by unfold line; fun_prop

private lemma band_y (y : ℝ) : I * y ∈ band := by norm_num [band]

private def mixed (s : ℂ) (n : ℕ) (x y : ℝ) :=
  (q (line x))⁻¹ ^ n * diff s (line x) (I * y)

private lemma measurable_mixed (s : ℂ) (n : ℕ) :
    Measurable (Function.uncurry (mixed s n)) := by
  have along {f : ℂ → ℂ} {g : ℝ × ℝ → ℂ} (hg : Continuous g)
      (h : ∀ p, AnalyticAt ℂ f (g p)) : Measurable (fun p => f (g p)) :=
    (continuous_iff_continuousAt.mpr
      (fun p => (h p).continuousAt.comp hg.continuousAt)).measurable
  have hc : Continuous (fun p : ℝ × ℝ => line p.1) := continuous_line.comp continuous_fst
  have he : Continuous (fun p : ℝ × ℝ => I * ofReal p.2) := by fun_prop
  have hu : Continuous (fun p : ℝ × ℝ => u (I * p.2)) :=
    continuous_iff_continuousAt.mpr
      (fun p => (u_analytic (band_y _)).continuousAt.comp (f := fun p : ℝ × ℝ => I * ofReal p.2)
        he.continuousAt)
  have hb := along hc fun _ => analytic_base (line_pos _)
  have hj := along hc fun _ => analytic_j (line_pos _)
  have hj' := along hu fun _ => analytic_j (u_im (band_y _))
  have hd := along he fun _ => analytic_density (band_y _)
  have hp := along hu fun _ => analyticAt_phi s (u_im (band_y _))
  exact ((continuous_q.comp hc).measurable.inv.pow_const n).mul
    (((hb.mul hd).div (measurable_const.sub (hj.mul hj'.inv))).mul hp)

variable {s : ℂ}

private lemma integrable_mixed (hs : s ∈ strip) (n : ℕ) :
    Integrable (Function.uncurry (mixed s n))
      ((volume.restrict (Ioc (-1) 1)).prod volume) := by
  have hc : Continuous (fun x => tau (line x)) :=
    continuous_iff_continuousAt.mpr
      (fun x => (analytic_tau (line_pos x)).continuousAt.comp continuous_line.continuousAt)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) (continuous_re.comp hc).continuousOn
  have neg := (tau_neg (line_pos x₀)).mpr (line_high x₀)
  obtain ⟨C, hC, h⟩ := separated (neg_pos.mpr neg)
  obtain ⟨A, hA, hp⟩ := phi_bound isCompact_singleton (singleton_subset_iff.mpr hs)
  let f (x : ℝ) := ‖(q (line x))⁻¹ ^ n‖ * C * A * rexp (Y (line x))
  have hf : Continuous f :=
    ((((continuous_q.comp continuous_line).inv₀ (fun _ => q_ne _)).pow _).norm.mul
      continuous_const |>.mul continuous_const).mul (continuous_im.comp hc).abs.rexp
  have he : Integrable (fun y : ℝ => rexp (-|y|)) := by
    simpa using integrable_exp_neg_abs zero_lt_one
  refine (hf.integrableOn_Ioc.mul_prod he).mono' (measurable_mixed s n).aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂volume.restrict (Ioc (-1:ℝ) 1), x ∈ Ioc (-1) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae]
  rintro ⟨x, y⟩ hx
  obtain ⟨-, hb⟩ := h _ (line_region hx) _ (band_y y) (by
    have hm : X (line x) ≤ (tau (line x₀)).re := hx₀ (Ioc_subset_Icc_self hx)
    exact le_trans (by simpa using neg_le_neg hm) (le_abs_self _))
  specialize hp s rfl _ (u_region (band_y y)).one
  change ‖mixed s n x y‖ ≤ f x * rexp (-|y|)
  rw [mixed, diff, norm_mul, norm_mul]
  simp only [I_mul_im, ofReal_re] at hb
  have hle : ‖form (line x) (I * y)‖ ≤ C * (rexp (Y (line x)) * rexp (-|y|)) := by
    rw [← Real.exp_add]
    apply hb.trans
    gcongr
    linarith [le_abs_self (|y| - Y (line x))]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hle hp (norm_nonneg _) (by positivity)) (norm_nonneg _)) (by
      unfold f; exact le_of_eq (by ring))

private lemma integral_mixed (s : ℂ) (n : ℕ) (y : ℝ) :
    kerCoeff n (u (I*y)) * deriv u (I*y) * phi s (u (I*y)) =
      1/2 * ∫ x in Ioc (-1) 1, mixed s n x y := by
  rw [kerCoeff, extract, mul_assoc, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [ker, mixed, diff, form, density, den, line]
  ring

lemma integrable_alpha (hs : s ∈ strip) (n : ℕ) :
    Integrable (fun y : ℝ => kerCoeff n (u (I*y)) * deriv u (I*y) * phi s (u (I*y))) := by
  simp only [integral_mixed]
  exact (integrable_mixed hs n).integral_prod_right.const_mul _

variable {G : ℂ → ℂ → ℂ}

private lemma extract_two (h : Solution G) (hs : s ∈ strip) (n : ℕ) :
    alpha s n = extract (G s) 2 n := by
  simp only [alpha, extract, integral_mixed]
  rw [integral_const_mul, ← integral_integral_swap (integrable_mixed hs n),
    mul_left_comm, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change _ = _ * G s (line x)
  rw [h.arc_eq hs (line_region hx) (line_high x)]
  simp only [mixed, arc, ofReal_zero, zero_add, integral_const_mul]
  rw [mul_left_comm]
  rfl

private lemma series_alpha (h : Solution G) (hs : s ∈ strip) :
    Series (G s) (alpha s) 0 := by
  have hb : BoundedAtFilter atI (G s) := by
    obtain ⟨C, -, hc⟩ := h.bound isCompact_singleton (singleton_subset_iff.mpr hs)
    apply (Asymptotics.isBigO_one_iff _).mpr
    refine ⟨C, ?_⟩
    change ∀ᶠ z in atI, ‖G s z‖ ≤ C
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 1)] with z hz
    rw [← apply_fold (h.periodic hs) z]
    exact hc s rfl _ (high_fold hz).1
  obtain ⟨a, ha⟩ := series_of (h.periodic hs) (fun z => h.analytic hs) hb
  have e : alpha s = a := funext fun n =>
    (extract_two h hs n).trans (ha.coeff 2 zero_lt_two n).symm
  rw [e]
  exact ha

lemma coeff (h : Solution G) (hs : s ∈ strip) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    alpha s n = extract (G s) t n := (series_alpha h hs).coeff t ht n

lemma series (h : Solution G) (hs : s ∈ strip) (hz : 0 < z.im) :
    HasSum (fun n => alpha s n * q z ^ n) (G s z) :=
  (series_alpha h hs).series _ hz

lemma rapid (h : Solution G) (hs : s ∈ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖G s (I*x) - alpha s 0‖ ≤ C * rexp (-x) := by
  let f (n : ℕ) := ‖alpha s (n+1)‖ * ‖q I‖ ^ n
  have shift {z : ℂ} (hz : 0 < z.im) :
      HasSum (fun n => alpha s (n+1) * q z ^ (n+1)) (G s z - alpha s 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (series h hs hz)
  have hf : Summable f := by
    have := (shift (z := I) (by simp)).summable.norm.div_const ‖q I‖
    simpa [norm_mul, pow_succ, ← mul_assoc, q_ne] using! this
  refine ⟨max 1 (∑' n, f n), zero_lt_one.trans_le (le_max_left ..), fun x hx => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  have hi : (I * x).im = x := by simp
  refine (shift (z := I*x) (by rw [hi]; linarith)).norm_le_of_bounded
    (hf.hasSum.mul_right _) (fun n => ?_)
  rw [norm_mul, norm_pow, pow_succ, ← mul_assoc, norm_q, hi]
  unfold f
  rw [norm_q, I_im, mul_one]
  gcongr <;> nlinarith [Real.pi_gt_three]

end Fourier
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

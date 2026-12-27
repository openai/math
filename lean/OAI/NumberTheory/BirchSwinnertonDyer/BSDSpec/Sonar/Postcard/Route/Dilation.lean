module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Bridge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route

open Trace Set Real MeasureTheory
open scoped ContDiff

open Filter
open scoped Topology

open Sums

section Fourier

variable {ψ : ℝ → ℂ} {X D : ℝ}

private lemma dilation (w : WindowSum) (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hp : 0 < D) :
    (↑(2*π) : ℂ) * w.run (fun t => ψ (t/D)) =
      ∫ ξ : ℝ, hat ψ ξ * w.FT (ξ / -D) := by
  let g (x) : ℂ := D * hat ψ (-D * x)
  have hg : Integrable g :=
    ((integrable_comp_mul_left_iff _ (neg_ne_zero.mpr hp.ne')).mpr
      (hat_integrable hc hs)).const_mul _
  have change' (u : ℝ → ℂ) : (∫ x, u x) = ∫ x, (D:ℂ) * u (-D * x) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, abs_neg, abs_of_pos hp,
      Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀]
    exact_mod_cast hp.ne'
  have hh : hat g = fun t => ↑(2*π) * ψ (t/D) := by
    funext t
    conv => rhs; rw [← hat_hat hc hs, hat, change']
    apply integral_congr_ae
    filter_upwards with x
    rw [show phase (-D*x) (-(t/D)) = phase x t from ?_, ← mul_assoc]
    have h : (D:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold phase; congr 1; push_cast; field_simp
  calc
    _ = w.run (hat g) := by
      rw [hh, WindowSum.run, WindowSum.run, mul_sub, Finset.mul_sum, ← integral_const_mul]
      simp_rw [mul_left_comm (↑(2*π):ℂ)]
    _ = ∫ ξ, g ξ * w.FT ξ := w.run_hat hg
    _ = _ := by
      conv => rhs; rw [change']
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hp.ne'), ← mul_assoc]

private lemma log_bound (hx : 1 ≤ X) (hl : 1 ≤ log X) (hd : 1 / X ≤ D) (ξ : ℝ) :
    log X + log (4 + |ξ / -D|) ≤ log X * (5 + |ξ|) := by
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hx' : 0 < X := by positivity
  have h : log (4 + |ξ / -D|) ≤ log ((4 + |ξ|)*X) := by
    apply log_le_log (by positivity)
    rw [add_mul, abs_div, abs_neg, abs_of_pos hp]
    have hd' : |ξ| / D ≤ |ξ| / (1/X) := by gcongr
    rw [one_div, div_inv_eq_mul] at hd'
    linarith
  rw [log_mul (by positivity) hx'.ne'] at h
  nlinarith [log_le_sub_one_of_pos (x := 4 + |ξ|) (by positivity), abs_nonneg ξ]

private lemma integrable_hat (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun ξ => (5 + |ξ|) * ‖hat ψ ξ‖) := by
  have h : ContDiff ℝ ∞ (iteratedDeriv 1 ψ) := by
    rw [iteratedDeriv_one]; exact (contDiff_infty_iff_deriv.mp hc).2
  refine (((hat_integrable hc hs).norm.const_mul 5).add
    (hat_integrable h (iter_short hc hs 1).compact).norm).congr (.of_forall fun ξ => ?_)
  simp [-iteratedDeriv_one, hat_iteratedDeriv hc hs, add_mul]

private lemma narrow (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) {c η : ℝ}
    (hc' : 0 < c) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^2 / √X ≤ 2*D →
      ∀ w : WindowSum,
        (∀ ξ, ‖w.FT ξ‖ ≤ c / √X * (log X + log (4+|ξ|))) →
          ‖w.run (fun t => ψ (t/D))‖ ≤ η * D := by
  let C := ∫ ξ, (5 + |ξ|) * ‖hat ψ ξ‖
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*c*C / η))] with X hx hl hη D hd w hw
  have hx' : 0 < X := by positivity
  have hd' : 1 / X ≤ D := by
    have h : 2 / X ≤ (log X)^2 / √X := by
      gcongr
      · nlinarith
      · rw [sqrt_le_iff]; constructor <;> nlinarith
    linarith [show 2/X=2*(1/X) by ring]
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hd'
  calc
    _ ≤ ‖(↑(2*π) : ℂ) * w.run (fun t => ψ (t/D))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [two_le_pi])
    _ ≤ c / √X * log X * C := by
      unfold C
      rw [dilation w hc hs hp, ← integral_const_mul]
      apply norm_integral_le_of_norm_le ((integrable_hat hc hs).const_mul _)
      filter_upwards with ξ
      rw [norm_mul]
      have := (hw (ξ / -D)).trans (mul_le_mul_of_nonneg_left
        (log_bound hx (by linarith) hd' ξ) (by positivity))
      convert! mul_le_mul_of_nonneg_left this (norm_nonneg (hat ψ ξ)) using 1
      ring
    _ ≤ η/2 * ((log X)^2 / √X) := by
      have h : c*C ≤ η/2*log X := by
        linarith [(div_le_iff₀ he).mp hη]
      convert! mul_le_mul_of_nonneg_right h (show 0 ≤ log X / √X from div_nonneg
        (by linarith) (by positivity)) using 1 <;> ring
    _ ≤ η/2 * (2*D) := by gcongr
    _ = _ := by ring

end Fourier

/-! ### Minorizing and majorizing the cutoff -/

private abbrev Bump := ContDiffBump (1/2 : ℝ)
private def bin (r : ℝ) : ℝ → ℝ :=
  (Ioc (1/2 - r) (1/2 + r)).indicator 1

private lemma bin_integrable (r : ℝ) : Integrable (bin r) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

private lemma bin_mass (r : ℝ) (hr : 0 ≤ r) : (∫ t, bin r t) = 2*r := by
  unfold bin
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith)]
  ring

private lemma in_out (p : Bump) : bin p.rIn ≤ ⇑p ∧ ⇑p ≤ bin p.rOut := by
  unfold bin
  constructor
  · intro x
    by_cases h : x ∈ Ioc (1/2-p.rIn) (1/2+p.rIn)
    · rw [indicator_of_mem h, p.one_of_mem_closedBall]
      · exact le_rfl
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [h.1, h.2]
    · rw [indicator_of_notMem h]
      exact p.nonneg
  · intro x
    by_cases h : x ∈ Ioc (1/2-p.rOut) (1/2+p.rOut)
    · rw [indicator_of_mem h]
      exact p.le_one
    · rw [indicator_of_notMem h, p.zero_of_le_dist]
      rw [Real.dist_eq]
      by_contra! hh
      obtain ⟨a, b⟩ := abs_lt.mp hh
      exact h ⟨by linarith, by linarith⟩

private lemma bump_integrable (p : Bump) : Integrable ⇑p :=
  p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport

private lemma envelope {ε : ℝ} (he : 0 < ε) :
    ∃ p q : Bump, ⇑p ≤ bin (1/2) ∧ bin (1/2) ≤ ⇑q ∧ (∫ t, q t) - (∫ t, p t) ≤ ε := by
  let a := min (ε/4) (1/4)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ ε/4 := min_le_left ..
  have ha'' : a ≤ 1/4 := min_le_right ..
  let p : Bump := ⟨1/2-a, 1/2, by linarith, by linarith⟩
  let q : Bump := ⟨1/2, 1/2+a, by linarith, by linarith⟩
  refine ⟨p, q, (in_out p).2, (in_out q).1, ?_⟩
  have h := sub_le_sub
    (integral_mono (bump_integrable q) (bin_integrable _) (in_out q).2)
    (integral_mono (bin_integrable _) (bump_integrable p) (in_out p).1)
  rw [bin_mass _ q.rOut_pos.le, bin_mass _ p.rIn_pos.le] at h
  apply h.trans
  change 2 * (1/2+a) - 2 * (1/2-a) ≤ _
  linarith

variable {f : ℝ → ℝ} {d : ℕ → ℂ} {M X D : ℝ}

private def cv (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private def response (d : ℕ → ℂ) (M X : ℝ) (f : ℝ → ℝ) (D : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  (L d 0 M X (cv fun t => f t * ψ (t/D))).re

private lemma response_le
    (hn : ∀ n, 0 ≤ (d n).re) (hx : 0 < X) (hm : M ≤ 1) (hp : 0 < D)
    {C : ℝ} (hc : Continuous f) (hs : HasCompactSupport f) (hb : ∀ x, f x ∈ Icc 0 C)
    {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v) (hle : u ≤ v) :
    response d M X f D u - response d M X f D v ≤
      C * D * ((∫ t, v t) - (∫ t, u t)) := by
  let z (ψ : ℝ → ℝ) (t : ℝ) := f t * ψ (t/D)
  have eq (ψ : ℝ → ℝ) : response d M X f D ψ =
      (test d X (cv (z ψ))).re - M * (∫ t, z ψ t) := by
    simp [response, L, z, cv, -Complex.ofReal_mul, integral_complex_ofReal]
  have sup (ψ : ℝ → ℝ) : Function.support (cv (z ψ)) ⊆ tsupport f := by
    intro t ht
    apply subset_tsupport
    simp only [Function.mem_support, cv, z, ne_eq, Complex.ofReal_eq_zero] at ht ⊢
    exact left_ne_zero_of_mul ht
  have test_le : (test d X (cv (z u))).re ≤ (test d X (cv (z v))).re := by
    rw [test_sum d hx hs (sup u), test_sum d hx hs (sup v),
      Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun n h => ?_
    simp [cv, z]
    gcongr
    · exact mul_nonneg (weight_nonneg ((finite_points hx hs).mem_toFinset.mp h).1) (hn n)
    · exact (hb _).1
    · exact hle _
  have hz (ψ : ℝ → ℝ) (hψ : Integrable ψ) : Integrable (z ψ) :=
    (hψ.comp_div hp.ne').bdd_mul hc.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hb x).1]
      exact (hb x).2)
  rw [eq, eq]
  calc
    _ ≤ M * ((∫ t, z v t) - ∫ t, z u t) := by linarith
    _ ≤ ∫ t, C * (v (t/D) - u (t/D)) := by
      rw [← integral_sub (hz v hv) (hz u hu), ← integral_const_mul]
      refine integral_mono (((hz v hv).sub (hz u hu)).const_mul _)
        (((hv.comp_div hp.ne').sub (hu.comp_div hp.ne')).const_mul _) (fun t => ?_)
      simp only [z, ← mul_sub, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (hb t).1 hm).trans (hb t).2)
        (sub_nonneg.mpr (hle _))
    _ = _ := by
      rw [integral_const_mul, integral_sub (hv.comp_div hp.ne') (hu.comp_div hp.ne'),
        Measure.integral_comp_div, Measure.integral_comp_div, abs_of_pos hp]
      simp only [smul_eq_mul]
      ring

private lemma cv_contDiff (hc : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cv f) :=
  Complex.ofRealCLM.contDiff.comp hc

private lemma cv_compact (hs : HasCompactSupport f) : HasCompactSupport (cv f) :=
  hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero

private lemma exists_window :
    ∃ (f : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ t, f t ∈ Icc 0 C) ∧ ∀ t ∈ Icc 0 1, f t = exp t := by
  let u : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f (t : ℝ) := u t * exp t
  have hc : ContDiff ℝ ∞ f := u.contDiff.mul contDiff_exp
  have hs : HasCompactSupport f := u.hasCompactSupport.mul_right
  obtain ⟨C, hC, hb⟩ := smooth_bound (cv_contDiff hc).continuous (cv_compact hs)
  refine ⟨f, C, hC, hc, hs,
    fun t => ⟨mul_nonneg u.nonneg (exp_pos _).le, ?_⟩, ?_⟩
  · exact (Complex.re_le_norm _).trans (hb t)
  · intro t ht
    unfold f
    rw [u.one_of_mem_closedBall, one_mul]
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht.1]
    exact ht.2

private lemma discrepancy_eq
    (hf : ∀ t ∈ Icc 0 1, f t = exp t) (hx : 0 < X) (hp : 0 < D) (h1 : D ≤ 1) :
    (S d 0 M (X * exp D) - S d 0 M X).re = X * response d M X f D (bin (1/2)) := by
  have h := Cut.discrepancy_interval (d := d) (M := M) le_rfl hx hp.le
  rw [exp_zero, mul_one] at h
  rw [h, response, Complex.re_ofReal_mul]
  have e : (Ioc 0 D).indicator (fun t => (exp t : ℂ)) =
      cv (fun t => f t * bin (1/2) (t/D)) := by
    funext t
    unfold cv bin
    norm_num
    have g : t/D ∈ Ioc 0 1 ↔ t ∈ Ioc 0 D := by
      rw [mem_Ioc, lt_div_iff₀ hp, div_le_iff₀ hp, zero_mul, one_mul, mem_Ioc]
    by_cases ht : t ∈ Ioc 0 D
    · rw [indicator_of_mem ht, indicator_of_mem (g.mpr ht)]
      simp [hf t ⟨ht.1.le, ht.2.trans h1⟩]
    · rw [indicator_of_notMem ht, indicator_of_notMem (g.not.mpr ht)]
      simp
  rw [e]

/-- For a suitable fixed smooth window. A nonnegative sequence with the given modulated
bound on the window has discrepancy o(length) on (X, X exp D] in the
indicated range (here measuring real-part discrepancy), hence
in particular on (X, X+√X log²X]. Uniform in the sequence and density. -/
lemma dilation_estimate :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ c : ℝ, 0 < c → ∀ η : ℝ, 0 < η → ∀ᶠ X in atTop,
    ∀ d : ℕ → ℂ, (∀ n, 0 ≤ (d n).re) → ∀ M : ℝ, M ≤ 1 →
      (∀ ξ, ‖F d 0 M X f ξ‖ ≤ c / √X * (log X + log (4+|ξ|))) →
      ∀ D : ℝ, 0 < D → D ≤ 1 → (log X)^2 / √X ≤ 2*D →
        |(S d 0 M (X * exp D) - S d 0 M X).re| ≤ η * (X * exp D - X) := by
  obtain ⟨f, C, hC, hc, hs, hb, hf⟩ := exists_window
  refine ⟨cv f, cv_contDiff hc, cv_compact hs, ?_⟩
  intro c hc' η he
  obtain ⟨p, q, hp, hq, hgap⟩ := envelope (ε := (η/2)/C) (by positivity)
  have ev (u : Bump) :=
    narrow (cv_contDiff u.contDiff) (cv_compact u.hasCompactSupport) hc'
      (η := η/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0, ev p, ev q] with X hx hp' hq' d hn M hm hF D hD h1 hD'
  obtain ⟨w, hw⟩ := exists_represents d 0 (M:ℂ) hx (cv_contDiff hc).continuous (cv_compact hs)
  rw [hw.ft] at hF
  have hr (u : Bump) :
      |response d M X f D u| ≤ ‖w.run (fun t => cv u (t/D))‖ := by
    rw [response, ← hw, show cv (fun t => f t * u (t / D)) =
      (fun t => cv f t * cv u (t/D)) from funext fun _ => Complex.ofReal_mul ..]
    exact Complex.abs_re_le_norm _
  have al := abs_le.mp ((hr p).trans (hp' D hD' w hF))
  have ar := abs_le.mp ((hr q).trans (hq' D hD' w hF))
  have bd : |response d M X f D (bin (1/2))| ≤ η * D := by
    have ml := response_le hn hx hm hD hc.continuous hs hb (bump_integrable p) (bin_integrable _) hp
    have mr := response_le hn hx hm hD hc.continuous hs hb (bin_integrable _) (bump_integrable q) hq
    have ip := integral_mono (bump_integrable p) (bin_integrable _) hp
    have iq := integral_mono (bin_integrable _) (bump_integrable q) hq
    have bound {a : ℝ} (h : a ≤ (∫ t, q t) - (∫ t, p t)) :
        C * D * a ≤ η / 2 * D := by
      rw [mul_right_comm, mul_comm C a]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp (h.trans hgap)) hD.le
    have ml' := ml.trans (bound (sub_le_sub_right iq _))
    have mr' := mr.trans (bound (sub_le_sub_left ip _))
    rw [abs_le]
    constructor <;> linarith
  rw [discrepancy_eq hf hx hD h1, abs_mul, abs_of_pos hx]
  apply (mul_le_mul_of_nonneg_left bd hx.le).trans
  rw [mul_left_comm]
  gcongr
  nlinarith [add_one_le_exp D]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma
import Mathlib.Analysis.Complex.Schwarz

/-!
# Elementary refinement of weak Stirling
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open Complex Set Filter
open scoped Topology

private def e (z : ℂ) := digamma z - log z

private theorem nat_lim :
    Tendsto (fun n : ℕ => e (n+1)) atTop (𝓝 0) := by
  have h := Real.tendsto_harmonic_sub_log_add_one.ofReal.sub_const (Real.eulerMascheroniConstant : ℂ)
  rw [sub_self] at h
  refine h.congr (fun n => ?_)
  dsimp [e]
  rw [ofReal_sub, ofReal_log (by positivity), digamma_def, logDeriv_apply,
    deriv_Gamma_nat, Gamma_nat_eq_factorial]
  push_cast
  have : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_div_cancel_left₀ _ this]
  ring

private theorem bounded : ∃ C, ∀ z : ℂ, 1 ≤ z.re → ‖e z‖ ≤ C := by
  obtain ⟨C,_,h⟩ := BSD.P1.norm_logDeriv_Gammaℝ_sub_log_le 2 (by norm_num)
  refine ⟨C + ‖log Real.pi + Real.log 2‖, fun z hz => ?_⟩
  have z0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hz2 : 2 ≤ (2*z).re := by simp; linarith
  specialize h _ hz2
  have hl := log_ofReal_mul (by norm_num : (0:ℝ) < 2) z0
  push_cast at hl
  rw [BSD.P1.logDeriv_Gammaℝ (by linarith), hl, show 2*z/2=z by ring] at h
  refine le_trans ?_ (add_le_add_left h _)
  unfold e
  rw [digamma_def]
  refine (le_of_eq ?_).trans (norm_add_le ..)
  congr 1; ring

private theorem avoid {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -m := by
  rintro rfl; simp at hz; exact (Nat.cast_nonneg m).not_gt hz

theorem digamma_analytic {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ digamma z := by
  have hd : DifferentiableOn ℂ Gamma {w | 0 < w.re} :=
    fun w hw => (differentiableAt_Gamma w (avoid hw)).differentiableWithinAt
  have ha := hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  exact ha.deriv.div ha (Gamma_ne_zero_of_re_pos hz)

private theorem lim (z : ℂ) :
    Tendsto (fun n : ℕ => e (n+z)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded
  have h : Tendsto (fun n : ℕ => dist (e (n+z)) (e (n+1))) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => (C+C) / n * dist z 1) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        (a := C+C)).mul_const (dist z 1)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₀
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (dist z 1))]
      with n hn
    rw [← dist_add_left (n : ℂ) z 1]
    have hw' (w : ℂ) (hw : w ∈ Metric.ball (n+1 : ℂ) n) : 1 ≤ w.re := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw
      have hr := (re_le_norm _).trans hw.le
      simp at hr
      linarith
    apply dist_le_div_mul_dist_of_mapsTo_ball
    · intro w hw
      have hw0 := lt_of_lt_of_le zero_lt_one (hw' w hw)
      exact ((digamma_analytic hw0).differentiableAt.sub
        (hasDerivAt_log (Or.inl hw0)).differentiableAt).differentiableWithinAt
    · intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (hC w (hw' w hw)) (hC _ (by simp)))
    · simpa
  exact nat_lim.congr_dist (h.congr fun _ => dist_comm ..)

private theorem step {z : ℂ} (hz : 0 < z.re) :
    ‖e z - e (z+1)‖ ≤ z.re⁻¹ - (z.re+1)⁻¹ := by
  let f (x : ℝ) := log (z+x)-x*z⁻¹
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt f ((z+x)⁻¹-z⁻¹) x := by
    have ha := ofRealCLM.hasDerivAt (x := x)
    have hx' : 0 < (z+ofRealCLM x).re := by simpa using add_pos_of_pos_of_nonneg hz hx.1
    simpa using! ((hasDerivAt_log (Or.inl hx')).comp x (ha.const_add z)).sub (ha.mul_const z⁻¹)
  have hbd (x : ℝ) (hx : x ∈ Icc 0 1) :
      ‖(z+x)⁻¹-z⁻¹‖ ≤ z.re⁻¹ - (z.re+1)⁻¹ := by
    have hx0 := hx.1
    have hp : 0 < ‖z‖ := hz.trans_le (re_le_norm z)
    have hn : z.re + x ≤ ‖z+x‖ := by simpa using re_le_norm (z+x)
    have hn0 := lt_of_lt_of_le (by positivity) hn
    rw [inv_sub_inv (norm_pos_iff.mp hn0) (norm_pos_iff.mp hp)]
    rw [show z-(z+x)=-(x:ℂ) by ring, norm_div, norm_neg, norm_real,
      Real.norm_of_nonneg hx0, norm_mul]
    apply le_trans (b := x/((z.re+x)*z.re))
    · gcongr
      exact re_le_norm z
    · field_simp
      nlinarith [hx.2]
  have hm := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hbd (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp [f] at hm
  unfold e
  rw [digamma_apply_add_one _ (avoid hz)]
  convert! hm using 2; ring

theorem stirling {z : ℂ} (hz : 0 < z.re) :
    ‖logDeriv Gamma z - log z‖ ≤ z.re⁻¹ := by
  have h : Tendsto (fun n : ℕ => ‖e z - e (n+z)‖) atTop (𝓝 ‖e z‖) := by
    simpa using ((lim z).const_sub (e z)).norm
  refine le_of_tendsto h (Eventually.of_forall fun n => ?_)
  apply le_trans (b := z.re⁻¹ - (n+z.re)⁻¹) _ (sub_le_self _ (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_right_comm _ 1 z, add_right_comm _ 1 z.re]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (e (n+z)) _).trans ?_
    have hs := step (show 0 < (n+z).re by simp; positivity)
    simp only [add_re, natCast_re] at hs
    exact (add_le_add ih hs).trans (by linarith)

theorem digamma_vertical (x : ℝ) (hx : 0 < x) (y : ℝ) :
    ‖digamma (x+I*y) - Real.log x‖ ≤ (1+|y|)/x := by
  have hc : Convex ℝ {w : ℂ | x ≤ w.re} := convex_halfSpace_ge reLm.isLinear _
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {w : ℂ | x ≤ w.re})
    (fun w hw => (hasDerivAt_log (Or.inl (hx.trans_le hw))).hasDerivWithinAt)
    (fun w hw => show ‖w⁻¹‖ ≤ x⁻¹ by
      rw [norm_inv]; exact inv_anti₀ hx (le_trans hw (re_le_norm w)))
    (x := (x:ℂ)) (by simp) (y := x+I*y) (by simp)
  rw [add_sub_cancel_left, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at h
  rw [ofReal_log hx.le]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (stirling (by simpa)) h).trans ?_)
  simp; exact le_of_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Log derivative on the right
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P1.MFunc
open Common Complex Filter Topology

variable {ι : Type*} [Euler.Base ι] {E : Euler ι}
variable {n p q : ℕ} {c : ℝ} {f : MFunc} {s : ℂ}

theorem right_ld (hE : E.Good 0)
    (h : ∀ s, 1 < s.re → f s = (s*(s-1))^n * arch p q c s * E.L s) (hs : 1 < s.re) :
    logDeriv (f / poleFactor n : MFunc) s = archLD p q c s + logDeriv E.L s := by
  have he : (f / poleFactor n : MFunc).toFun =ᶠ[𝓝 s] fun z => arch p q c z * E.L z := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    have hp := poleFactor_right n hz
    rw [div_eq_mul_inv, mul_comm, mul_apply_left (by simp [hp]), inv_apply, h z hz,
      ← poleFactor_apply, mul_assoc, inv_mul_cancel_left₀ (ord_zero.mp hp)]
  have h₀ : 0 < s.re := by linarith
  have h₁ : 0 + 1 < s.re := by simpa
  rw [logDeriv_congr he, logDeriv_fun_mul s (arch_ne _ _ _ h₀) (hE.L_ne_zero h₁)
    (arch_analytic _ _ _ h₀).differentiableAt (hE.analyticAt_L h₁).differentiableAt,
    logDeriv_arch _ _ _ h₀]

theorem poleFactor_bound (n : ℕ) (hs : 2 ≤ s.re) :
    ‖logDeriv (poleFactor n) s‖ ≤ n * (2:ℝ) := by
  rw [poleFactor_log n (by linarith), norm_mul, norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le ..).trans ?_
  rw [norm_inv, norm_inv]
  have hf : Far s := .inl hs
  have h0 : 1 ≤ ‖s‖ := by simpa using hf.dist (a := 0) (by simp)
  have h1 := hf.dist (a := 1) (by simp)
  linarith [inv_le_one_of_one_le₀ h0, inv_le_one_of_one_le₀ h1]

end BSD.P1.MFunc
namespace BSD.P1
open Set Common Complex MFunc

-- T here is any convenient comparable scale for Stirling.
private theorem gamma_est :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ), 2 ≤ z.re → ∀ T, ‖z‖ ≤ 8*T → T ≤ 8*‖z‖ →
      ‖logDeriv Gammaℝ z - ↑(Real.log T / 2 : ℝ)‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := norm_logDeriv_Gammaℝ_sub_log_le 2 (by norm_num)
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨(C + (Real.log 8 + Real.pi))/2, by positivity, fun z hz T h₁ h₂ => ?_⟩
  have hn : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hp : 0 < T := by linarith
  have hu := Real.log_le_log hn h₁
  have hl := Real.log_le_log hp h₂
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  rw [Real.log_mul (by norm_num) hn.ne'] at hl
  rw [le_div_iff₀' (by norm_num)]
  nth_rw 1 [← show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [← norm_mul, mul_sub]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (log z) _).trans (add_le_add (H _ hz) ?_)
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, log_re, log_im, ofReal_re, ofReal_im, sub_zero]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_arg_le_pi _)

/-- Splitting off the clearing factor from the log derivative on the right. -/
theorem xi_ld_split (A : ArtinRep ℚ) {z : ℂ} (hz : 1 < z.re) :
    logDeriv (xi A) z = logDeriv (poleFactor A.invDim) z +
      logDeriv (xi A / poleFactor A.invDim : MFunc) z := by
  have hp := poleFactor_right A.invDim hz
  have hu : (xi A / poleFactor A.invDim).ord z = 0 := by
    rw [ord_div, hp, xi_right_ord _ hz.le, sub_zero]
  simpa only [mul_div_cancel] using log_mul hp hu

theorem xi_ld_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ArtinRep ℚ) (z : ℂ), 2 ≤ z.re →
      ∀ T, ‖z‖ ≤ 4*T → T ≤ 4*‖z‖ →
      ‖logDeriv (xi A) z - ↑((A.logConductor + A.dim * Real.log T)/2 : ℝ)‖ ≤ A.dim * C := by
  obtain ⟨C, hC, hc⟩ := gamma_est
  let B := Euler.bound (FPlace ℚ) 2 0
  have hB : 0 ≤ B := Euler.bound_nonneg ..
  refine ⟨2 + (C + B), by positivity, fun A z hz T h₁ h₂ => ?_⟩
  have hn := hz.trans (re_le_norm z)
  let L := Real.log T / 2
  have hg : ‖logDeriv Gammaℝ z - ↑L‖ ≤ C := hc z hz T (by linarith) (by linarith)
  have hg' : ‖logDeriv Gammaℝ (z+1) - ↑L‖ ≤ C := by
    have h := norm_add_le z 1
    have h' := norm_sub_le (z+1) 1
    simp only [norm_one, add_sub_cancel_right] at h h'
    exact hc (z+1) (by simp; linarith) T (by linarith) (by linarith)
  have ha : ‖archLD A.dPlus A.dMinus A.logConductor z -
      ↑((A.logConductor + A.dim * Real.log T)/2 : ℝ)‖ ≤ A.dim * C := by
    rw [← A.dPlus_add_dMinus, archLD, Nat.cast_add, add_mul _ _ C]
    have hp (n : ℕ) {w : ℂ} (hw : ‖w - ↑L‖ ≤ C) : ‖n * (w - ↑L)‖ ≤ n * C := by
      rw [norm_mul, norm_natCast]
      gcongr
    refine le_trans ?_ ((norm_add_le ..).trans (add_le_add (hp _ hg) (hp _ hg')))
    apply le_of_eq
    congr 1
    unfold L; push_cast; ring
  have hz' : 1 < z.re := by linarith
  rw [xi_ld_split A hz', right_ld A.euler_good (xi_right _) hz', add_sub_assoc,
    add_sub_right_comm, mul_add, mul_add _ C]
  refine (norm_add_le ..).trans (add_le_add ((poleFactor_bound _ hz).trans ?_)
    ((norm_add_le ..).trans (add_le_add ha ?_)))
  · gcongr
    exact A.invDim_le
  · exact A.euler_good.norm_logDeriv_le A.euler_degree (by norm_num) (by simpa)

theorem xi_ld_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ArtinRep ℚ) (z : ℂ), 2 ≤ z.re →
      ∀ T, 2 ≤ T → ‖z‖ ≤ 4*T → T ≤ 4*‖z‖ →
      ‖logDeriv (xi A) z‖ ≤ C * (A.logConductor + A.dim * Real.log T) := by
  obtain ⟨C, hC, hc⟩ := xi_ld_sharp
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := C / Real.log 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D+1/2, by positivity, fun A z hz T hT h₁ h₂ => ?_⟩
  rw [add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ((hc A z hz T h₁ h₂).trans ?_) ?_)
  · rw [mul_add]
    refine le_add_of_nonneg_of_le (mul_nonneg hD.le A.logConductor_nonneg) ?_
    rw [mul_left_comm]
    have hd : C ≤ D * Real.log T := by
      rw [← div_mul_cancel₀ C h2.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hT) hD.le
    gcongr
  · have : 0 ≤ A.logConductor + A.dim * Real.log T :=
      add_nonneg A.logConductor_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

end BSD.P1

end OAI.NumberTheory.BirchSwinnertonDyer

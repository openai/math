module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Euler.Euler
public import Mathlib.Analysis.Analytic.Order

/-!
# Regularizing ζ and ζ*; fixed-strip bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open scoped Real

/-- Entire function, w(w−1)ζ*(w) off 0 and 1. -/
def Xi (w : ℂ) := 1 + w * (w-1) * completedRiemannZeta₀ w

variable {w : ℂ}

lemma Xi_eq (h0 : w ≠ 0) (h1 : w ≠ 1) :
    Xi w = w * (w-1) * completedRiemannZeta w := by
  unfold Xi
  rw [completedRiemannZeta_eq]
  have := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

lemma Xi_reflect (w : ℂ) : Xi (1-w) = Xi w := by
  unfold Xi
  rw [completedRiemannZeta₀_one_sub]; ring

lemma anaXi (w : ℂ) : AnalyticAt ℂ Xi w :=
  analyticAt_const.add ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
    (differentiable_completedZeta₀.analyticAt _))

lemma Xi_order_finite (w : ℂ) : analyticOrderAt Xi w ≠ ⊤ := by
  exact (show AnalyticOnNhd ℂ Xi univ from fun z _ => anaXi z)
    |>.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1) (mem_univ w)
      (by rw [analyticOrderAt_eq_zero.mpr (.inr (by simp [Xi]))]; simp)

/-- Shifted gamma to avoid a singularity at 0. -/
def arch2 (w : ℂ) := 2 * π * Gammaℝ (w+2)

/-- Regularized zeta, (w−1)ζ(w). -/
def reg (w : ℂ) := Xi w / arch2 w

lemma gammaAnalytic (hw : 0 < w.re) : AnalyticAt ℂ Gammaℝ w := by
  have := (differentiable_Gammaℝ_inv.analyticAt w).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hw))
  rw [← inv_inv Gammaℝ]; exact this

lemma arch2_an (hw : -1 < w.re) : AnalyticAt ℂ arch2 w :=
  analyticAt_const.mul ((gammaAnalytic (w := w+2) (by simp; linarith))
    |>.comp (f := fun z => z+2) (analyticAt_id.add analyticAt_const))

lemma arch2_ne (hw : -1 < w.re) : arch2 w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

lemma reg_an (hw : -1 < w.re) : AnalyticAt ℂ reg w :=
  (anaXi _).div (arch2_an hw) (arch2_ne hw)

lemma reg_eq (hw : w ≠ 1) : reg w = (w-1) * riemannZeta w := by
  rw [reg, riemannZeta_eq_mul_completedRiemannZeta₀, ← mul_div_assoc]
  congr 1
  · unfold Xi
    have := sub_ne_zero.mpr (Ne.symm hw)
    field_simp; ring
  · rw [arch2, Gammaℝ_def, show (w+2)/2 = w/2+1 by ring,
      show -w/2 = -(w+2)/2 + 1 by ring, cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),
      cpow_one]
    ring

lemma Xi_order (hw : -1 < w.re) (h : w ≠ 1) :
    analyticOrderAt Xi w = analyticOrderAt riemannZeta w := by
  let u := fun z => arch2 z * (z-1)
  have he : Xi =ᶠ[𝓝 w] u * riemannZeta := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hw),
      eventually_ne_nhds h] with z hz hn
    rw [Pi.mul_apply]
    dsimp only [u]
    rw [mul_assoc, ← reg_eq hn, reg, mul_div_cancel₀ _ (arch2_ne hz)]
  have au : AnalyticAt ℂ u w := (arch2_an hw).mul (analyticAt_id.sub analyticAt_const)
  have un : u w ≠ 0 := mul_ne_zero (arch2_ne hw) (sub_ne_zero.mpr h)
  rw [analyticOrderAt_congr he, analyticOrderAt_mul au (analyticOn_riemannZeta _ h),
    analyticOrderAt_eq_zero.mpr (.inr un), zero_add]

/-- Analytic prolongation from a smaller half-plane. -/
lemma prolong {f g : ℂ → ℂ} {a b : ℝ}
    (af : ∀ z, a < z.re → AnalyticAt ℂ f z)
    (ag : ∀ z, a < z.re → AnalyticAt ℂ g z)
    (e : ∀ z : ℂ, b < z.re → f z = g z) (hw : a < w.re) : f w = g w := by
  obtain ⟨x, hx⟩ := exists_gt (max a b)
  have hx' : max a b < (x : ℂ).re := hx
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq af ag
    (convex_halfSpace_re_gt a).isPreconnected (max_lt_iff.mp hx').1
    ((continuous_re.continuousAt.eventually (lt_mem_nhds (max_lt_iff.mp hx').2)).mono e) hw

lemma reg_bound (hw : -(1/2) ≤ w.re) : ‖reg w‖ ≤ 3 * (1 + ‖w‖)^3 := by
  have e : reg w = (w+1)/2 + w*(w+1)*(w-1)*high Euler.err (w+1) := by
    apply prolong (g := fun z => (z+1)/2 + z*(z+1)*(z-1)*high Euler.err (z+1))
      (b := 1) (fun _ => reg_an) _ _ (by linarith)
    · intro z hz
      refine AnalyticAt.add (by fun_prop) (AnalyticAt.mul (by fun_prop) ?_)
      exact AnalyticAt.fun_comp (Euler.power.analyticAt_high (by simp; linarith)) (by fun_prop)
    · intro z hz
      exact (reg_eq (ne_of_apply_ne re hz.ne')).trans (Euler.formula hz)
  rw [e]
  apply (norm_add_le ..).trans
  have hp : ‖w+1‖ ≤ 1 + ‖w‖ := by grw [norm_add_le]; simp [add_comm]
  have hm : ‖w-1‖ ≤ 1 + ‖w‖ := by grw [norm_sub_le]; simp [add_comm]
  have h : 0 < (w+1).re := by simp; linarith
  have hh := (Euler.power.bound_high h).trans
    (show _ ≤ 2 by rw [sub_zero, div_le_iff₀ h]; simp; linarith)
  simp only [norm_div, norm_mul, Complex.norm_ofNat]
  grw [hp, hm, hh]
  nlinarith [norm_nonneg w, pow_nonneg (norm_nonneg w) 3]

def mu (n : ℕ) : ℂ := ArithmeticFunction.moebius n

lemma mu_sum (hw : 1 < w.re) : LSeriesSummable mu w :=
  ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw

lemma zeta_mu (hw : 1 < w.re) : riemannZeta w * LSeries mu w = 1 := by
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
  exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw

lemma reg_lower {c : ℝ} (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w.re = c → δ ≤ ‖reg w‖ := by
  let C := ∑' n, ‖LSeries.term mu (c:ℂ) n‖
  have hC : 0 < C + 1 := by unfold C; positivity
  refine ⟨_, div_pos (sub_pos.mpr hc) hC, fun w he => (div_le_iff₀ hC).mpr ?_⟩
  have hw : 1 < w.re := he.symm ▸ hc
  have le : ‖LSeries mu w‖ ≤ C + 1 := by
    have sw : Summable (LSeries.term mu w) := mu_sum hw
    refine (norm_tsum_le_tsum_norm sw.norm).trans ?_
    simp [C, LSeries.norm_term_eq, he]
  grw [← le, ← norm_mul, reg_eq (ne_of_apply_ne re hw.ne'), mul_assoc, zeta_mu hw, mul_one]
  simpa [he] using re_le_norm (w - 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

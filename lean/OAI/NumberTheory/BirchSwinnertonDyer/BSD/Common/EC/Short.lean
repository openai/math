module
public import OAI.NumberTheory.BirchSwinnertonDyer.Moments
import OAI.NumberTheory.BirchSwinnertonDyer.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Small first ordinate
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

private def D (n : ℕ) := -(tc (deriv root) n).re

private theorem ODE : (fun z => deriv root z - z * deriv root z) =ᶠ[𝓝 0]
    fun z => (-1/2)*root z := by
  filter_upwards [(isOpen_analyticAt ℂ root).mem_nhds root_unit.analytic]
    with z (hz : AnalyticAt ℂ root z)
  have h := hz.differentiableAt.hasDerivAt.pow 2
  simp only [Pi.pow_def, root_sq, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  have h1 := h.unique ((hasDerivAt_id' z).const_sub 1)
  linear_combination (root z) * h1/2 - deriv root z * (root_sq z)

private theorem D_rule (n : ℕ) :
    D n = -(n+1:ℝ) * (tc root (n+1)).re := by
  have h : tc (deriv root) n = (n+1:ℂ) * tc root (n+1) := by
    rw [tc_succ]; field_simp
  unfold D
  rw [h]; simp; ring

private def dd (n : ℕ) := D n - D (n+1)

private theorem dd_eq (n : ℕ) : dd n = D n / (2 * (n+1)) := by
  have e := congrFun (tc_congr ODE) (n+1)
  have h := root_unit.analytic.deriv
  rw [tc_sub h (by fun_prop), tc_shift h, tc_const_mul] at e
  have r := congrArg re e
  norm_num at r
  rw [dd, show D n / (2 * (n+1)) = -(tc root (n+1)).re/2 by rw [D_rule]; field_simp]
  unfold D
  linarith

private theorem ratio (c : ℝ) (hc : c < 1) : ∃ n, c * dd n < dd (n+1) := by
  have hd (n : ℕ) : D (n+1) = (n + 1/2) * D n / (n+1) := by
    have h := dd_eq n
    unfold dd at h
    field_simp at h ⊢
    linarith
  have hp (n : ℕ) : 0 < D n := by
    induction n with
    | zero =>
      have h := ODE.eq_of_nhds
      simp [root_zero] at h
      norm_num [D, tc_zero, h]
    | succ n ih => rw [hd]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*c-1/2)/(1-c))
  rw [div_lt_iff₀ (by linarith)] at hn
  use n
  have := hp n
  rw [dd_eq,dd_eq,hd n]; push_cast
  field_simp
  linarith

private theorem bound_tc_iter (n : ℕ) :
    ∃ C, ∀ E : EC ℚ, ‖tc (E.euler.logL ∘ root) n‖ ≤ C := by
  have h := root_unit.analytic
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ root z ∧ -1/2+5/4 < (root z).re :=
    Eventually.and ((isOpen_analyticAt ℂ root).mem_nhds h)
      (((continuous_re.tendsto _).comp h.continuousAt).eventually
      (lt_mem_nhds (by norm_num [root_zero])))
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨↑(2:ℕ) * Euler.bound (FPlace ℚ) (5/4) 0 / R^n,fun E => ?_⟩
  have g := E.eulerCompatible.good
  rw [tc, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm, ← mul_div_assoc]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
  · refine DifferentiableOn.diffContOnCl_ball ?_ (subset_refl _)
    intro z hz
    obtain ⟨ha,hm⟩ := hb hz
    exact ((g.analyticAt_logL (by linarith)).comp ha).differentiableAt.differentiableWithinAt
  · intro z hz
    exact g.norm_logL_le E.degree_le (by norm_num) (hb (Metric.sphere_subset_closedBall hz)).2.le

private def theta (z : ℂ) := Gamma (1 + root z)
private theorem unit_theta : UnitG theta := by
  let f (z : ℂ) := Gamma (↑(1:ℕ)+1-1*z)
  have hf : UnitG f := unit_gamma 1 1
  let g (z : ℂ) := 1-root z
  have hg : g 0 = 0 := by simp [g,root_zero]
  rw [show theta = f ∘ g by funext z; simp [theta,f,g]]
  exact ⟨by rw [Function.comp_apply,hg]; exact hf.pos,
    (show AnalyticAt ℂ f (g 0) by rw [hg]; exact hf.analytic).comp
      (analyticAt_const.sub root_unit.analytic)⟩

private theorem central_eq (E : EC ℚ) (n : ℕ) :
    E.page.g 1 n = Real.log E.page.A * (tc root n).re + (lc theta n).re +
      (tc (E.euler.logL ∘ root) n).re := by
  have h0 : -1/2+1 < (root 0).re := by norm_num [root_zero]
  let b : ℂ := Real.log E.page.A
  have h := root_unit.analytic
  have ha : AnalyticAt ℂ (fun z => b * root z) 0 := analyticAt_const.mul h
  have he := (E.eulerCompatible.good.analyticAt_logL h0).comp h
  have hg := unit_theta.log
  rw [g, show E.page.radical 1 = fun z => log ((E.page.G ∘ root) z) by
    funext z; simp [radical,root]]
  change (lc _ _).re = _
  rw [lc_of_exp (((ha.add hg).add he).continuousAt)]
  · rw [show tc (_ + _) n = _ from tc_add (ha.add hg) he n,
      show tc (_ + _) n = _ from tc_add ha hg n, tc_const_mul]
    simp [b,lc]
  · have hq : (E.euler.logL 1).im = 0 :=
      conj_eq_iff_im.mp (by rw [E.eulerCompatible.isReal.conj_logL,map_one])
    simp [unit_theta.log_real,root_zero,b,hq]
  · filter_upwards [((continuous_re.tendsto _).comp h.continuousAt).eventually (lt_mem_nhds h0),
      unit_theta.analytic.continuousAt.eventually_ne unit_theta.pos.ne'] with z hz ht
    rw [Function.comp_apply,E.G_euler _ hz,factor, cpow_def_of_ne_zero
      (ofReal_ne_zero.mpr E.page_A_pos.ne'), ← ofReal_log E.page_A_pos.le,
      Pi.add_apply,Pi.add_apply,exp_add,exp_add,exp_log ht]
    rfl

private theorem central_bound (n : ℕ) : ∃ C, ∀ E : EC ℚ,
    |E.page.v 1 (n+1) + E.page.r/2 - D n * Real.log E.page.A| ≤ C := by
  obtain ⟨C,hC⟩ := bound_tc_iter (n+1)
  refine ⟨(n+1) * (|(lc theta (n+1)).re| + C), fun E => ?_⟩
  rw [v, sub_add_cancel, E.central_eq, D_rule, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((abs_add_le (lc theta (n+1)).re _).trans
    (add_le_add le_rfl ((abs_re_le_norm _).trans (hC E)))) (show 0 ≤ (n:ℝ)+1 by positivity))
  rw [← abs_neg (a := _ + _)]
  nth_rw 3 [← abs_of_pos (show (0:ℝ)<n+1 by positivity)]
  rw [← abs_mul]
  apply le_of_eq
  congr 1; ring

private def dv (E : EC ℚ) (n : ℕ) := E.page.v 1 (n+1) - E.page.v 1 (n+2)

private theorem dv_bound (n : ℕ) : ∃ C, ∀ E : EC ℚ,
    |E.dv n - dd n * Real.log E.page.A| ≤ C := by
  obtain ⟨B,hB⟩ := central_bound n
  obtain ⟨C,hC⟩ := central_bound (n+1)
  refine ⟨B+C,fun E => ?_⟩
  rw [dv,dd,abs_le]
  constructor <;> linarith [abs_le.mp (hB E),abs_le.mp (hC E)]

variable [HalfPlane]

private theorem dv_decay (E : EC ℚ) (n : ℕ) {b : ℝ} (hb : 0 < b)
    (h : b ≤ E.page.first) :
    E.dv (n+1) ≤ weight 1 b * E.dv n := by
  have hw (k : ℕ) := (E.page_moments (by decide : 0 < 1)).weights (k+1) (by omega)
  apply hasSum_le _ ((hw (n+1)).sub (hw (n+2))) (((hw n).sub (hw (n+1))).mul_left _)
  intro t
  by_cases ht : E.page.m t = 0
  · simp [ht]
  have hbt := h.trans (E.page_first.2 ⟨t.prop, ht⟩)
  have hl : weight 1 t ≤ weight 1 b := by
    unfold weight; gcongr
  obtain ⟨hp,hu⟩ := weight_range (by decide : 0 < 1) t.prop
  have hz : 0 ≤ E.page.m t * weight 1 t ^ (n+1) * (1-weight 1 t) :=
    mul_nonneg (by positivity) (by linarith)
  convert mul_le_mul_of_nonneg_right hl hz using 1 <;> ring

theorem first_small (b : ℝ) (hb : 0 < b) :
    ∃ N, ∀ E : EC ℚ, N ≤ E.page.N → E.page.first < b := by
  obtain ⟨hp,hu⟩ := weight_range (by decide : 0 < 1) hb
  obtain ⟨n, hn⟩ := ratio _ hu
  obtain ⟨B,hB⟩ := dv_bound n
  obtain ⟨C,hC⟩ := dv_bound (n+1)
  have h : Tendsto (fun N : ℕ => Real.log (Real.sqrt N / (2*Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.eventually (eventually_gt_atTop ((weight 1 b * B + C)/(dd (n+1) - weight 1 b*dd n))))
  refine ⟨N,fun E hE => ?_⟩
  have hg := hN _ hE
  change _ < Real.log E.page.A at hg
  rw [div_lt_iff₀ (by linarith)] at hg
  by_contra! he
  linarith [E.dv_decay n hb he, mul_le_mul_of_nonneg_left (abs_le.mp (hB E)).2 hp.le,
    (abs_le.mp (hC E)).1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

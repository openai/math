module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Counting the Euler contribution
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

open Nat (Primes)

/-- Term at pᵏ for parameters u=trace and d=determinant. -/
def part (a j p : ℕ) (u d : ℤ) (k : ℕ) : ℝ :=
  let q := (p:ℝ)^k
  powerSum u d k * (a * Real.log q)^j / (k * q^(a+1) * j.factorial)

end BSDSpec.Taylor.Page

namespace BSD.Common.EC
open scoped ComplexOrder
open Complex Filter Set Topology
open Nat (Primes)
open BSDSpec.Taylor Page

variable (E : EC ℚ) (p : Primes)

theorem page_det : E.page.det p = E.detCoeff p := by
  simp [det, page_N, detCoeff, degree_two]

private theorem power_roots (u d : ℤ) (x y : ℂ) (h : x+y = u) (g : x*y = d)
    (k : ℕ) : (powerSum u d k:ℂ) = x^k + y^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [powerSum]
  | one => simp [powerSum, h]
  | more k h0 h1 =>
      rw [powerSum]
      push_cast
      rw [h0,h1,← h,← g]
      ring

open Polynomial in
private theorem roots_quad (hd : E.degree p = 2) :
    ∃ x y : ℂ, x+y = E.ap p ∧ x*y = E.detCoeff p ∧
      (E.euler (ratPlace p)).roots = {x/p.val,y/p.val} := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((E.ap p:ℂ)^2 - 4*p.val) (show (0:ℕ) < 2 by decide)
  rw [detCoeff, _root_.ite_eq_left hd]
  let x := (E.ap p + z) / 2
  let y := (E.ap p - z) / 2
  have hs : x+y = E.ap p := by unfold x y; ring
  have hm : x*y = p.val := by unfold x y; linear_combination - hz/4
  push_cast
  refine ⟨x,y,hs,hm, ?_⟩
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have e : E.euler (ratPlace p) =
      (X-C (x / p.val)) * (X-C (y / p.val)) := by
    have v : (p.val:ℂ)⁻¹ = (x/p.val) * (y/p.val) := by
      field_simp; exact hm.symm
    rw [E.euler_of_two hd, ← hs, add_div, map_add, v, map_mul]
    ring
  rw [e, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp

theorem page_power (k : ℕ) (hk : 0 < k) :
    E.euler.tr (ratPlace p) k = powerSum (E.ap p) (E.page.det p) k / (p.val:ℂ)^k := by
  rw [page_det, Euler.tr]
  by_cases hd : E.degree p = 2
  · obtain ⟨x,y,hs,hm,hr⟩ := E.roots_quad p hd
    rw [power_roots _ _ x y hs hm, hr]
    simp [div_pow, add_div]
  rw [detCoeff, _root_.ite_eq_right hd, power_roots _ _ (E.ap p) 0 (add_zero _) (by simp),
      zero_pow hk.ne', add_zero]
  rcases (show E.degree p = 0 ∨ E.degree p = 1 by have := E.degree_le p; omega) with h|h
  · rw [E.euler_of_zero h, E.ap_of_zero h]
    simp [hk.ne']
  · rw [E.euler_of_one h]; simp [div_pow]

private def w (a : ℕ) (z : ℂ) := a-a*z

private theorem tc_term (a n j : ℕ) :
    tc (fun z => E.euler.logTerm (ratPlace p) n (w a z)) j =
      part a j p (E.ap p) (E.page.det p) (n+1) := by
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  let k := n+1
  let q := (p.val:ℂ)^k
  let t := (powerSum (E.ap p) (E.page.det p) k : ℂ)
  let b := (a:ℂ)*(k * Real.log p.val)
  have e (z : ℂ) : E.euler.logTerm (ratPlace p) n (w a z) =
      t/(k*q^(a+1)) * exp (b*z) := by
    have ex : ((p.val:ℂ) ^ (-w a z)) ^ k = exp (b*z) / q^a := by
      rw [cpow_def_of_ne_zero hp, ← exp_nat_mul]
      unfold b q
      rw [ofReal_log (by positivity), ofReal_natCast,
        ← pow_mul, ← cpow_natCast, cpow_def_of_ne_zero hp, ← exp_sub]
      congr 1; unfold w; push_cast; ring
    rw [Euler.logTerm, page_power _ _ _ (by omega)]
    change (t/q) * ((p.val:ℂ) ^ (-w a z)) ^ k / (n+1) = _
    rw [ex, pow_succ]
    simp only [k, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [funext e, tc_const_mul]
  unfold tc
  rw [iteratedDeriv_cexp_const_mul]
  unfold q b t k part
  simp only [Real.log_pow]
  push_cast
  simp only [mul_zero, exp_zero, mul_one]
  exact (div_mul_div_comm ..)

private theorem w_zero {a : ℕ} (ha : 0 < a) : -1/2 + 5/4 < (w a 0).re := by
  simp [w]; linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]

def chunk (a j : ℕ) (i : Primes × ℕ) :=
  part a j i.1 (E.ap i.1) (E.page.det i.1) (i.2+1)

private theorem tc_euler {a : ℕ} (ha : 0 < a) (j : ℕ) :
    HasSum (fun i => (E.chunk a j i:ℂ)) (tc (E.euler.logL ∘ w a) j) := by
  let s := {z | -1/2 + 5/4 < (w a z).re}
  let F (i : FPlace ℚ × ℕ) (z : ℂ) := E.euler.logTerm i.1 i.2 (w a z)
  have hw (z) : AnalyticAt ℂ (w a) z := by unfold w; fun_prop
  have hf (i z) : AnalyticAt ℂ (F i) z := (E.euler.analyticAt_logTerm ..).comp (hw z)
  have g := E.eulerCompatible.good
  have lim : TendstoLocallyUniformlyOn (fun S z => ∑ i ∈ S, F i z)
      (E.euler.logL ∘ w a) atTop s := by
    have hr := (Euler.summable_majorant (ι := FPlace ℚ)
      (show 1 < (5:ℝ)/4 by norm_num)).mul_left (↑(2:ℕ):ℝ)
    apply (tendstoUniformlyOn_tsum hr
      (f := F) (fun i z (hz : -1/2 + 5/4 < _) =>
        g.norm_logTerm_le hz.le _ _ (E.degree_le i.1))).tendstoLocallyUniformlyOn.congr_right
    intro z hz
    change -1/2 + 5/4 < (w a z).re at hz
    exact (g.hasSum_logTerm (by linarith)).tsum_eq
  have ho : IsOpen s := isOpen_lt continuous_const (continuous_re.comp (by unfold w; fun_prop))
  have h := tc_limit ho (w_zero ha) lim
    (Eventually.of_forall fun S => DifferentiableOn.fun_sum fun i _ z _ =>
      (hf i z).differentiableAt.differentiableWithinAt) j
  refine h.congr fun S => ?_
  unfold tc
  rw [iteratedDeriv_fun_sum (fun i _ => (hf i 0).contDiffAt), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => E.tc_term i.1 a i.2 j

theorem G_euler (z : ℂ) (hz : -1/2 + 1 < z.re) :
    E.page.G z = E.page.factor z * exp (E.euler.logL z) := by
  rw [E.eulerCompatible.good.exp_logL hz]
  have : E.page.L (1+z) = E.euler.L z := by
    rw [page_L, E.entireL_eq_L (by simp; linarith)]
    change E.euler.L (1+z-1) = _
    rw [add_sub_cancel_left]
  rw [← this, Page.L, add_sub_cancel_left, Page.G, ← factor_u E.page_A_pos z (by linarith)]
  ring

theorem chunk_sum {a : ℕ} (ha : 0 < a) (j : ℕ) :
    HasSum (E.chunk a j) (E.page.h a j - E.page.arch a j) := by
  have hs (k : ℕ) := E.tc_euler ha k
  have hf (k : ℕ) := (summable_ofReal.mp (hs k).summable).hasSum
  have ht (k : ℕ) := (hs k).unique (hasSum_ofReal.mpr (hf k))
  have hu : UnitG (E.page.factor ∘ w a) := unit_factor E.page_A_pos a a
  have hw : AnalyticAt ℂ (w a) 0 := by unfold w; fun_prop
  have hwa : -1/2 + 1 < (w a 0).re := by linarith [w_zero ha]
  have hl := (E.eulerCompatible.good.analyticAt_logL hwa).comp hw
  have eq : tc (E.page.linear a) j =
      E.page.arch a j + tc (E.euler.logL ∘ w a) j := by
    change lc (E.page.G ∘ w a) j = _
    rw [lc_of_exp (hu.log.continuousAt.add hl.continuousAt),
      ← lc_arch E.page_A_pos a j]
    · exact tc_add hu.log hl j
    · have h0 := ht 0
      rw [tc_zero] at h0
      rw [Pi.add_apply, add_im, hu.log_real, h0, ofReal_im, zero_add]
    · filter_upwards [hu.analytic.continuousAt.eventually_ne hu.pos.ne',
        ((continuous_re.tendsto _).comp hw.continuousAt).eventually
          (lt_mem_nhds hwa)] with z hz hzr
      rw [Pi.add_apply, exp_add, exp_log hz]
      exact E.G_euler _ hzr
  rw [h, eq, ht, add_re, ofReal_re, ofReal_re, add_sub_cancel_left]
  exact hf j

theorem power_bound (k : ℕ) (hk : 0 < k) :
    |(powerSum (E.ap p) (E.page.det p) k:ℝ)| ≤ 2 * Real.sqrt ((p.val:ℝ)^k) := by
  have h := E.eulerCompatible.good.norm_tr_le (ratPlace p) k
  change _ ≤ E.degree p * ((p.val:ℝ)^((-1:ℝ)/2))^k at h
  rw [E.page_power p k hk, norm_div, norm_pow, norm_natCast,
    ← ofReal_intCast, norm_real, Real.norm_eq_abs] at h
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow] at h
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp.le, mul_comm (k:ℝ), Real.rpow_mul_natCast hp.le]
  have e : (p.val:ℝ)^((-1:ℝ)/2) * p.val = (p.val:ℝ)^((1:ℝ)/2) := by
    rw [← Real.rpow_add_one hp.ne']; norm_num
  rw [e] at h
  apply h.trans; gcongr
  exact_mod_cast E.degree_le p

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer

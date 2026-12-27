module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Enhance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Sinc filters

Average a spectral test over the vertical segment, with an exponential factor.
In time, this multiplies by a sinc translated to the chosen node.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open Complex MeasureTheory Filter Set
open scoped Real Topology ContDiff

def fan (r t : ℝ) (h : ℂ → ℂ) (z : ℂ) :=
  ∫ u : ℝ in 0..1,
    let v := r*(2*u-1)
    exp (-I*v*t)*h (z+I*v)

private theorem entire {f : ℂ → ℝ → ℂ} (f' : ℂ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ z u, HasDerivAt (fun w => f w u) (f' z u) z) :
    Differentiable ℂ (fun z => ∫ u in 0..1, f z u) := by
  intro z
  have cont (w) : Continuous (f w) := hf.comp (continuous_const.prodMk continuous_id)
  have cont' : Continuous (f' z) := hf'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hf'.continuousOn
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun w => (cont w).aestronglyMeasurable))
    ((cont z).intervalIntegrable 0 1).1
    cont'.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu w hw => hM (w,u) ⟨hw,hu.1.le,hu.2⟩)
    (integrable_const M)
    (ae_of_all _ fun u w _ => hd w u)).2.differentiableAt

private theorem sinc_int (r : ℝ) :
    (∫ u : ℝ in 0..1, exp ((↑(r*(2*u-1)) : ℂ)*I)) = (Real.sinc r : ℂ) := by
  by_cases hr : r = 0
  · simp [hr]
  simp_rw [show ∀ u, r*(2*u-1)=2*r*u+ -r by intro; ring]
  rw [intervalIntegral.integral_comp_mul_add (fun v : ℝ => exp (v*I))
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hr),
    mul_zero, zero_add, show 2*r*1+ -r=r by ring, integral_exp_mul_I_eq_sinc,
    real_smul]
  have : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp

theorem sinc_smooth : ContDiff ℝ ∞ (fun r => (Real.sinc r : ℂ)) := by
  let f (z : ℂ) (u : ℝ) := exp (z * ((2*u-1)*I))
  have hf : Differentiable ℂ (fun z => ∫ u in 0..1, f z u) := by
    refine entire (fun z u => f z u * ((2*u-1)*I)) (by unfold f; fun_prop)
      (by unfold f; fun_prop) (fun z u => ?_)
    simpa using ((hasDerivAt_id' z).mul_const ((2*u-1)*I)).cexp
  simp_rw [← sinc_int]
  push_cast
  simp_rw [mul_assoc (c := I)]
  exact (hf.contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff

private theorem cross {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    (hint : ∀ u, Integrable (g u))
    (N : ℝ) (hn : ∀ u, ∫ s, ‖g u s‖ = N) :
    Integrable (fun s => ∫ u in 0..1, g u s) ∧
     (∫ u in 0..1, ∫ s, g u s) = ∫ s, ∫ u in 0..1, g u s := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 1)).prod volume) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨ae_of_all _ hint, ?_⟩
    simp only [Function.uncurry_apply_pair, hn]
    exact integrable_const _
  exact ⟨hi.integral_prod_right, integral_integral_swap hi⟩

private def phase (r t s u : ℝ) := exp ((↑(r*(s-t)*(2*u-1)) : ℂ)*I)

private theorem phase_abs (r t s u : ℝ) : ‖phase r t s u‖ = 1 := by
  simp [phase, norm_exp]

private theorem forth_fan (r t : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (hf' : HasCompactSupport f) :
    forth (fun s => f s * Real.sinc (r*(s-t))) = fan r t (forth f) := by
  funext z
  let F (s : ℝ) := exp (z*s)*f s
  have h (u : ℝ) : Integrable fun s => F s * phase r t s u :=
    (forth_int hf hf' z).mul_bdd (by unfold phase; fun_prop)
      (ae_of_all _ fun _ => (phase_abs ..).le)
  have hx := (cross (by unfold F phase; fun_prop) h (∫ s, ‖F s‖)
    (fun _ => by simp only [norm_mul, phase_abs, mul_one])).2
  simp only [intervalIntegral.integral_const_mul, phase, sinc_int] at hx
  simp only [forth, ← mul_assoc]
  dsimp [F] at hx
  rw [← hx]
  unfold fan
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  dsimp
  rw [forth, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp
  rw [mul_right_comm, ← exp_add, ← mul_assoc, ← exp_add]
  congr 2
  push_cast; ring

private theorem back_fan (r t : ℝ) {h : ℂ → ℂ} (hh : Continuous h)
    (hl : Line h) (s : ℝ) :
    Integrable (fun v : ℝ => exp (-I*v*s) * fan r t h (I*v)) ∧
      back (fan r t h) s = back h s * Real.sinc (r*(s-t)) := by
  let F (v : ℝ) := exp (-I*v*s) * h (I*v)
  have hi : Integrable F := back_int hl s
  have hx := cross
    (g := fun u v => F (v+r*(2*u-1)) * phase r t s u)
    (by unfold F phase; fun_prop)
    (fun u => (hi.comp_add_right _).mul_const _)
    (∫ v, ‖F v‖)
    (fun u => by
      simp only [norm_mul, phase_abs, mul_one]
      exact integral_add_right_eq_self (fun v => ‖F v‖) _)
  have hx₁ (v : ℝ) :
      (∫ u in 0..1, F (v+r*(2*u-1)) * phase r t s u) =
        exp (-I*v*s) * fan r t h (I*v) := by
    rw [fan, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    dsimp [F, phase]
    rw [mul_right_comm, ← exp_add, ← mul_assoc, ← exp_add, ofReal_add, mul_add I]
    congr 2
    push_cast; ring
  simp only [hx₁] at hx
  simp only [integral_mul_const, integral_add_right_eq_self, intervalIntegral.integral_const_mul,
    phase, sinc_int] at hx
  refine ⟨hx.1, ?_⟩
  rw [back, back, ← hx.2]
  dsimp [F]; ring

theorem enhance (r t : ℝ) :
    Enhance |r| 1 (fun s => Real.sinc (r*(s-t))) (fan r t) where
  rad := abs_nonneg _
  smooth := sinc_smooth.comp (by fun_prop)
  bound s := by simpa using Real.abs_sinc_le_one (r*(s-t))
  continuous hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) _ _
  diff {h} hh := by
    have hc := hh.continuous
    have hd := hh.deriv.continuous
    refine entire (fun z u => let v := r*(2*u-1); exp (-I*v*t) * deriv h (z+I*v))
      (by fun_prop) (by fun_prop) (fun z u => ?_)
    exact HasDerivAt.const_mul _ ((hh _).hasDerivAt.comp_add_const _ _)
  norm_le hh z b hb := by
    unfold fan
    rw [one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := b)
      (fun u hu => ?_)).trans (by simp)
    dsimp
    rw [norm_mul, norm_exp,
      show (-I*(↑(r*(2*u-1)):ℂ)*t).re = 0 by simp, Real.exp_zero, one_mul]
    apply hb
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [uIoc_of_le zero_le_one] at hu
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  translate h a z := by simp only [fan, add_right_comm z _ a]
  forth_mul hf hf' := forth_fan r t hf hf'
  line hh hl := by simpa [Line] using (back_fan r t hh hl 0).1
  back_mul hh hl s := (back_fan r t hh hl s).2

theorem sinc_abs_le {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, ← one_div]
  gcongr
  exact Real.abs_sin_le_one _

open intervalIntegral in
private theorem unit_box (x : ℝ) (hx : 1 ≤ x) :
    (∫ t in -x..x, Real.sinc t ^ 2) ≤ 4 := by
  let f (t) := Real.sinc t ^ 2
  have hi (a b) : IntervalIntegrable f volume a b :=
    (Real.continuous_sinc.pow 2).intervalIntegrable ..
  have hs := integral_comp_neg (a := 0) (b := x) f
  simp only [f, Real.sinc_neg, neg_zero] at hs
  rw [← integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
  change (∫ t in -x..0, Real.sinc t ^ 2) + _ ≤ _
  rw [← hs]
  suffices (∫ t in 0..x, f t) ≤ 1+1 by exact (add_le_add this this).trans (by norm_num)
  rw [← integral_add_adjacent_intervals (hi 0 1) (hi 1 x)]
  apply add_le_add
  · refine (integral_mono_on zero_le_one (hi ..) (g := fun _ => 1)
      intervalIntegrable_const (fun t _ => ?_)).trans (by simp)
    simpa [f] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one t) 2
  · have ne (t) (ht : t ∈ uIcc 1 x) : t ≠ 0 := by
      rw [uIcc_of_le hx] at ht
      exact (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hc : IntervalIntegrable (fun t => t⁻¹^2) volume 1 x :=
      ((continuousOn_id.inv₀ ne).pow 2).intervalIntegrable
    refine (integral_mono_on hx (hi ..) hc (fun t ht => ?_)).trans ?_
    · have ht' : 0 < t := zero_lt_one.trans_le ht.1
      simpa [f, abs_of_pos ht'] using pow_le_pow_left₀ (abs_nonneg _) (sinc_abs_le ht'.ne') 2
    · rw [integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹) _ hc]
      · rw [inv_one]
        linarith [show 0 ≤ x⁻¹ by positivity]
      intro t ht
      simpa [inv_pow] using! (hasDerivAt_inv (ne t ht)).neg

theorem sinc_l2 (r : ℝ) (hr : 0 < r) :
    Integrable (fun t => Real.sinc (r*t)^2) ∧ (∫ t, Real.sinc (r*t)^2) ≤ 4/r := by
  have hc : Continuous (fun t => Real.sinc (r*t)^2) := by fun_prop
  have h : ∀ᶠ x in atTop, (∫ t in -x..x, Real.sinc (r*t)^2) ≤ 4/r := by
    filter_upwards [eventually_ge_atTop (1/r)] with x hx
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sinc t ^ 2) hr.ne',
      mul_neg, smul_eq_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (unit_box _ ((div_le_iff₀' hr).mp hx)) (by positivity)
  refine (fun hi => ⟨hi, le_of_tendsto
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) h⟩)
    (integrable_of_intervalIntegral_norm_bounded (4/r) (fun x => (hc.intervalIntegrable _ _).1)
      tendsto_neg_atTop_atBot tendsto_id ?_)
  simpa [Real.norm_eq_abs] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

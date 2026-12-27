module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Limits

/-! Saturating any cold continuous upper profile of the same exponential mass. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open Fan MeasureTheory Real

namespace Melt

variable {F f : ℝ → ℝ}
variable (mono : Monotone F)
variable (cont : Continuous F)
variable (step : ∀ x y, x ≤ y → F x + (y-x) - F y ≤ exp (y-x) * f x - f y)

def cash (F f : ℝ → ℝ) (x : ℝ) := (f x - 1 - F x) * exp (-x)

include mono cont step

theorem diff_aux (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    cash F f y - cash F f x ≤
    (∫ t in x..y, F t * exp (-t)) + (y-x)/2^n * (exp (-x) - exp (-y)) := by
  have c : Continuous (fun t => F t * exp (-t)) := by fun_prop
  induction n generalizing x y with
  | zero =>
    have lo : F x * (exp (-x) - exp (-y)) ≤ (∫ t in x..y, F t * exp (-t)) := by
      rw [← integral_exp, ← intervalIntegral.integral_comp_neg,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact c.intervalIntegrable ..
      · intro t ht; gcongr; exact mono ht.1
    rw [pow_zero,div_one]
    have e := mul_le_mul_of_nonneg_right (step x y h) (exp_pos (-y)).le
    rw [sub_mul (exp (y-x) * f x),mul_right_comm (exp (y-x)),← exp_add,
      show y-x + -y = -x by ring] at e
    have slack := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
    rw [← exp_add, show x-y + -x = -y by ring] at slack
    unfold cash
    linarith
  | succ n ih =>
    let z := (x+y)/2
    have a := ih (show x ≤ z by unfold z; linarith)
    have b := ih (show z ≤ y by unfold z; linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable x z) (c.intervalIntegrable z y),pow_succ]
    dsimp only [z] at *
    linear_combination a + b

theorem mass {r C D : ℝ}
    (pos : ∀ x, 0 ≤ F x)
    (growth : ∀ x, 0 ≤ x → F x ≤ C + x)
    (lo : ∀ x, r * exp x ≤ f x)
    (hi : ∀ x, f x ≤ 1 + D * exp x ^ 2)
    (integ : Integrable (fun t => F t * exp (-t))) :
    r ≤ ∫ t, F t * exp (-t) := by
  let M := ∫ t, F t * exp (-t)
  have bound (x : ℝ) (hx : 0 ≤ x) : cash F f x - cash F f (-x) ≤ M := by
    have h : -x ≤ x := by linarith
    have := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop
      (x- -x)).mul_const (exp (- -x) - exp (-x))).const_add
        (∫ t in -x..x, F t * exp (-t))
    rw [zero_mul, add_zero] at this
    apply (ge_of_tendsto' this (fun n => diff_aux mono cont step n h)).trans
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_le_integral integ
      (Eventually.of_forall fun t => mul_nonneg (pos t) (exp_pos _).le)
  have lim := (((tendsto_exp_neg_atTop_nhds_zero.const_mul (1+C+D)).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_add M)
  rw [mul_zero,add_zero,add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have lower := mul_le_mul_of_nonneg_right (sub_le_sub (sub_le_sub (lo x) (le_refl 1))
    (growth x hx)) (exp_pos (-x)).le
  have upper := mul_le_mul_of_nonneg_right (sub_le_sub (sub_le_sub (hi (-x)) (le_refl 1))
    (pos (-x))) (exp_pos x).le
  have b := bound x hx
  rw [cash,cash,neg_neg] at b
  have one : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  linear_combination lower + upper + b + (D * exp (-x) - r) * one

end Melt

/-- Comparison principle for continuous functions by positive weighted integral. -/
theorem eq_by_mass {F G w : ℝ → ℝ}
    (cf : Continuous F) (cg : Continuous G) (cw : Continuous w)
    (hw : ∀ x, 0 < w x)
    (hf : Integrable (fun x => F x * w x)) (hg : Integrable (fun x => G x * w x))
    (le : ∀ x, F x ≤ G x)
    (h : (∫ x, G x * w x) ≤ ∫ x, F x * w x) : F = G := by
  have p x := sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le x) (hw x).le)
  have a : (fun x => G x * w x - F x * w x) =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg p (hg.sub hf)).mp
    apply le_antisymm _ (integral_nonneg p)
    rwa [integral_sub hg hf,sub_nonpos]
  have e := Measure.eq_of_ae_eq a ((cg.mul cw).sub (cf.mul cw)) continuous_const
  exact funext fun x => mul_right_cancel₀ (hw x).ne' (sub_eq_zero.mp (congrFun e x)).symm

variable {a : Ambient} {A : Slot} [Live A]
variable (ha : a.Rated A)
variable (x : ℝ) (G : Fan)

include ha

private theorem late (c : ℝ) :
    exp ((wire x).sep G (a.rate A) / 2) * exp c ≤
      exp (S a A (wire x) G x 1 c) := by
  rw [← exp_add, exp_le_exp, sep_comm]
  simpa only [mul_one] using (short_stat a (wire x) G ha x one_pos c).2.2.1

private theorem early : ∃ D : ℝ, ∀ c : ℝ,
    exp (S a A (wire x) G x 1 c) ≤ 1 + D * exp c ^ 2 := by
  let s : ℝ := 1/2
  have hs : 0 < s := by unfold s; norm_num
  let b := G.sep (wire x) (a.rate A) / (2*s)
  refine ⟨exp (b/s), fun c => ?_⟩
  have z := (short_stat a (wire x) G ha x hs c).2
  rw [sep_self,zero_div] at z
  have h := (S_anti a (wire x) G ha x c hs (show s ≤ 1 by unfold s; norm_num)).trans z.2.2
  have p : 0 ≤ pool s 0 (b+c) := z.1.trans z.2.2
  have e : pool s 0 (b+c) ≤ pool s 0 (b+c) / s :=
    (le_div_iff₀ hs).mpr (mul_le_of_le_one_right p (by unfold s; norm_num))
  apply (exp_le_exp.mpr (h.trans e)).trans_eq
  rw [pool_exp hs,zero_div,exp_zero,add_div,exp_add,
    show c/s = c+c by unfold s; ring, exp_add,sq]

/-- Saturation at strictly positive slot rate. -/
theorem call_eq (hr : 0 < a.rate A)
    {g : ℝ → ℝ} (cg : Continuous g)
    (upper : ∀ c, call a A (wire x) G c ≤ g c)
    (hi : Integrable (fun c => g c * exp (-c)))
    (e : (∫ c, g c * exp (-c)) = exp ((wire x).sep G (a.rate A) / 2)) :
    call a A (wire x) G = g := by
  have pos := call_nonneg a (wire x) G ha
  have cf := continuous_call a (wire x) G ha
  have hf : Integrable (fun c => call a A (wire x) G c * exp (-c)) := by
    apply hi.mono' ((cf.mul (by fun_prop)).aestronglyMeasurable)
    refine Eventually.of_forall (fun c => ?_)
    rw [Pi.mul_apply,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pos c) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (upper c) (exp_pos _).le
  refine eq_by_mass cf cg (by fun_prop) (fun c => exp_pos (-c)) hf hi upper (e.trans_le ?_)
  obtain ⟨D,tail⟩ := early ha x G
  refine Melt.mass (f:=fun c => exp (S a A (wire x) G x 1 c))
    (call_mono a (wire x) G ha) cf ?_ pos
    (C:=call a A G (wire x) 0) ?_ (late ha x G) tail hf
  · intro c d h
    simpa using increment a G ha hr x c (sub_nonneg.mpr h)
  · intro c hc
    rw [call_comm a (wire x) G ha]
    exact add_le_add (call_mono a G (wire x) ha (neg_nonpos.mpr hc)) le_rfl

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

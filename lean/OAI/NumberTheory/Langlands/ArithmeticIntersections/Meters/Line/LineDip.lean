module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local energy formula for profile readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter MeasureTheory Set Real Measurements
open scoped ENNReal Topology
open ENNReal (ofReal)

namespace Line

/-- Bounded nonnegative temperature along log shell. -/
structure Valid (a b B : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  bound : ∀ u ∈ Ioc a b, f u ∈ Icc 0 B

def cost (a b : ℝ) (f : ℝ → ℝ) := ∫ u in Ioc a b, f u

def gap (a b : ℝ) (f g : ℝ → ℝ) := ∫ u in Ioc a b, |f u - g u|

def energy (a b : ℝ) (f g : ℝ → ℝ) := ∫ u in Ioc a b, (f u - g u)^2

private def r (a b : ℝ) (f g : ℝ → ℝ) (h : ℝ) :=
  ∫ u in Ioc a b, max (|f u - g u|-h) 0

variable {a b B : ℝ} {f g : ℝ → ℝ}

lemma Valid.const {x : ℝ} (hx : x ∈ Icc 0 B) : Valid a b B (fun _ => x) :=
  ⟨continuous_const, fun _ _ => hx⟩

lemma energy_const (hab : a ≤ b) (x y : ℝ) :
    energy a b (fun _ => x) (fun _ => y) = (b-a)*(x-y)^2 := by
  rw [energy, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]

@[simp] lemma gap_self (a b : ℝ) (f : ℝ → ℝ) : gap a b f f = 0 := by simp [gap]

lemma triangle (x : ℝ) :
    (∫ h in Ioi (0:ℝ), max (|x|-h) 0) = x^2/2 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 |x|) measurableSet_Ioi
    Ioc_subset_Ioi_self]
  · trans ∫ h in Ioc 0 |x|, |x|-h
    · exact setIntegral_congr_fun measurableSet_Ioc fun h hh =>
        max_eq_left (sub_nonneg.mpr hh.2)
    · rw [← intervalIntegral.integral_of_le (abs_nonneg _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      nlinarith [sq_abs x]
  · intro h hh
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun e => hh.2 ⟨hh.1,e.le⟩))

private lemma tri_i (x : ℝ) :
    IntegrableOn (fun h => max (|x|-h) 0) (Ioi 0) := by
  by_cases hx : x = 0
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact (max_eq_right (by rw [hx, abs_zero]; exact sub_nonpos.mpr (le_of_lt hh))).symm
  · by_contra e
    have := triangle x
    rw [integral_undef e] at this
    exact (show 0 < x^2/2 by positivity).ne this

private lemma data (hf : Valid a b B f) (hg : Valid a b B g) :
    Dipola (r a b f g) (energy a b f g) (gap a b f g) B := by
  have hf' := hf.continuous
  have hg' := hg.continuous
  have hi : Integrable (Function.uncurry fun u h => max (|f u - g u|-h) 0)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun u => tri_i (f u - g u), ?_⟩
      simp only [Function.uncurry, norm_of_nonneg (le_max_right _ (0:ℝ)), triangle]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · unfold Function.uncurry
      fun_prop
  constructor
  · exact fun _ _ => integral_nonneg fun u => le_max_right _ _
  · exact hi.integral_prod_right
  · intro h _ hh
    rw [r, setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) _, integral_zero]
    intro u hu
    obtain ⟨hf₁,hf₂⟩ := hf.bound u hu
    obtain ⟨hg₁,hg₂⟩ := hg.bound u hu
    exact max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
  · simp only [r, sub_zero, max_eq_left (abs_nonneg (_ : ℝ)), gap]
  · unfold r energy
    rw [← integral_integral_swap hi]
    simp only [triangle, integral_div]
    ring

/-- Horizontal lift. -/
def lift (f : ℝ → ℝ) (x : ℝ) := max x 0 * f (-log x)

def rect (f g : ℝ → ℝ) (H : ℝ) (z : Plane) : ℝ :=
  max (lift f z.re) (lift g z.re + H*z.im)

def fee (a b : ℝ) (f g : ℝ → ℝ) (H : ℝ) :=
  ∫⁻ z, ofReal (rect f g H z) ∂(strip a b)

@[fun_prop]
lemma rect_measurable (hf : Measurable f) (hg : Measurable g) (H : ℝ) :
    Measurable (rect f g H) := by unfold rect lift; fun_prop

lemma rect_nonneg (hf : Valid a b B f) (g : ℝ → ℝ) (H : ℝ) (z : Plane)
    (hz : z.re ∈ radial a b) : 0 ≤ rect f g H z := by
  apply le_max_of_le_left
  unfold lift
  rcases le_or_gt z.re 0 with h|h
  · rw [max_eq_right h, zero_mul]
  · apply mul_nonneg (le_max_right ..)
    change |z.re| ∈ Ico _ _ at hz
    rw [abs_of_pos h] at hz
    refine (hf.bound _ ⟨?_,?_⟩).1
    · linarith [(log_lt_iff_lt_exp h).mpr hz.2]
    · linarith [(le_log_iff_exp_le h).mpr hz.1]

private def part (x y h : ℝ) := max x (y + h) + max 0 (-h)

private lemma pair (x y h : ℝ) (hh : 0 ≤ h) :
    part x y h + part x y (-h) = x + y + 2*h + max (|x-y|-h) 0 := by
  unfold part
  rw [max_eq_left (neg_nonpos.mpr hh), neg_neg, max_eq_right hh]
  grind [abs_eq_max_neg]

private lemma pint (H y : ℝ) (hf : Valid a b B f) (hg : Valid a b B g) :
    let v := ∫ u in Ioc a b, part (f u) (g u) (H*y)
    slice a b (fun z => ofReal (rect f g H z)) y = ofReal v ∧ 0 ≤ v := by
  have hp : IntegrableOn (fun u => max (f u) (g u + H*y)) (Ioc a b) :=
    (hf.continuous.max (hg.continuous.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hn : IntegrableOn (fun _ => max 0 (-(H*y))) (Ioc a b) := integrable_const _
  refine slice_real (fun u hu => ?_) hp hn (integral_add hp hn)
  simp only [rect, lift, max_eq_left (exp_pos (-u)).le,
    max_eq_right (neg_nonpos.mpr (exp_pos (-u)).le), zero_mul, zero_add, log_exp, neg_neg]
  refine ⟨⟨?_, (hf.bound u hu).1.trans (le_max_left ..)⟩, ?_, le_max_left ..⟩
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_max_of_nonneg _ _ (exp_pos _).le, mul_add,
      exp_neg, mul_inv_cancel_left₀ (exp_pos _).ne', mul_inv_cancel_left₀ (exp_pos _).ne']
    rw [show exp u * (H * (y * (exp u)⁻¹)) = H*y by field_simp]
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_max_of_nonneg _ _ (exp_pos _).le,
      mul_zero, exp_neg,
      show exp u * (H * (y * -(exp u)⁻¹)) = -(H*y) by field_simp]

theorem price (hab : a ≤ b) (hf : Valid a b B f) (hg : Valid a b B g) {H : ℝ} (hH : 0 ≤ H) :
    Dip H (b-a) (cost a b f + cost a b g) (energy a b f g) (gap a b f g) B (fee a b f g H) := by
  have hc := add_nonneg (setIntegral_nonneg measurableSet_Ioc
    (fun u hu => (hf.bound u hu).1) (μ := volume)) (setIntegral_nonneg measurableSet_Ioc
      (fun u hu => (hg.bound u hu).1) (μ := volume))
  refine dip hH (sub_nonneg.mpr hab) hc (data hf hg)
    (rect_measurable hf.continuous.measurable hg.continuous.measurable H).ennreal_ofReal.aemeasurable ?_
  intro y hy
  rw [(pint H y hf hg).1, (pint H (-y) hf hg).1, ← ENNReal.ofReal_add
    (pint H y hf hg).2 (pint H (-y) hf hg).2]
  apply congrArg
  have hf' := hf.continuous
  have hg' := hg.continuous
  have hi (F : ℝ → ℝ) (h : Continuous F) : IntegrableOn F (Ioc a b) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have e : 2*(b-a)*H*y = ∫ _u : ℝ in Ioc a b, 2*(H*y) := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← integral_add, mul_neg, e, r, ← integral_add (hi _ hf') (hi _ hg'), ← integral_add,
    ← integral_add]
  · exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => pair _ _ _ (by positivity)
  all_goals apply hi; try unfold part
  all_goals fun_prop

end Line

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

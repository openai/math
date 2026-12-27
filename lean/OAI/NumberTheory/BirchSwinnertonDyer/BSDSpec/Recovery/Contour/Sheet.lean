module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Line
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set BSD.P1
open BSD.Sonar.Line hiding re one_le
open scoped Real Topology

local notation "Strip" => Icc (1 : ℝ) 2

/-- Symmetric paired product. D is the completed log derivative. -/
structure Sheet (m : ℝ → ℝ) (D : ℂ → ℂ) : Prop where
  mult (τ) : ∃ k : ℕ, m τ = k
  even (τ) : m (-τ) = m τ
  cont {z} (hz : z.re ∈ Strip) : ContinuousAt D z
  paired {z} (hz : z.re ∈ Strip) :
    HasSum (fun τ : Ioi (0:ℝ) => m τ * (2*z) / (((τ:ℝ):ℂ)^2 + z^2))
      (D z - m 0 / z)

def slot (τ : ℝ) (z : ℂ) := (z-I*τ)⁻¹ - I*τ / (1+(τ:ℂ)^2)

private theorem apart (τ : ℝ) {z : ℂ} (hz : z.re ∈ Strip) :
    z-I*τ ≠ 0 := by
  intro h
  replace h := congrArg re h
  simp at h
  linarith [hz.1]

theorem bound (τ : ℝ) {z : ℂ} (hz : z.re ∈ Strip) :
    ‖slot τ z‖ ≤ 3 / (1+τ^2) * ‖z‖^3 := by
  have key : slot τ z * ((1+τ^2 : ℝ):ℂ) = z + (1-z^2)*(z-I*τ)⁻¹ := by
    have := apart τ hz
    have ne : 1+(τ:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+τ^2 ≠ 0)
    unfold slot
    push_cast
    field_simp
    linear_combination τ^2 * I_sq
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hnorm : ‖(z-I*τ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num)
      (hz.1.trans (by simpa using re_le_norm (z-I*τ)))).trans (by norm_num)
  calc
    _ = ‖slot τ z * ((1+τ^2 : ℝ):ℂ)‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖z‖ + (1+‖z‖^2)*1 := by
      rw [key]; refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      gcongr
      refine (norm_sub_le ..).trans ?_
      rw [norm_one, norm_pow]
    _ ≤ _ := by
      have hz' := hz.1.trans (re_le_norm z)
      nlinarith [pow_two ‖z‖]

namespace Sheet

local notation "Half" => Ioi (0:ℝ)

private theorem split (g : ℝ → ℂ) (a : ℂ) (hp : Summable (fun τ : Half => g τ))
    (hs : HasSum (fun τ : Half => g τ + g (-τ)) (a - g 0)) : HasSum g a := by
  let b := ∑' τ : Half, g τ
  have hm : HasSum ((fun τ => g (-τ)) ∘ (Subtype.val : Half → ℝ)) (a - g 0 - b) :=
    (hs.sub hp.hasSum).congr_fun (by simp)
  have hm' := (Equiv.neg ℝ).hasSum_iff.mpr (hasSum_subtype_iff_indicator.mp hm)
  have hp' : HasSum ((Half).indicator g) b := hasSum_subtype_iff_indicator.mp hp.hasSum
  rw [show a = a - g 0 - b + b + g 0 by ring]
  refine ((hm'.add hp').add (hasSum_ite_eq 0 (g 0))).congr_fun (fun τ => ?_)
  rcases lt_trichotomy τ 0 with h|rfl|h
  · simp [indicator, h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [indicator, h, not_lt.mpr h.le, h.ne']

variable {m D} (s : Sheet m D)
include s

theorem nonneg (τ) : 0 ≤ m τ := by
  obtain ⟨k,hk⟩ := s.mult τ
  rw [hk]; positivity

private theorem half_moment : Summable (fun τ : Half => m τ / (1+(τ:ℝ)^2)) := by
  apply summable_ofReal.mp
  refine ((s.paired (z := 1) (by norm_num)).summable.div_const 2).congr (fun τ => ?_)
  push_cast
  ring

theorem term (τ) {z : ℂ} (hz : z.re ∈ Strip) :
    ‖(m τ : ℂ) * slot τ z‖ ≤ m τ / (1+τ^2) * 3 * ‖z‖^3 := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (s.nonneg τ)]
  exact (mul_le_mul_of_nonneg_left (bound τ hz) (s.nonneg τ)).trans_eq (by ring)

theorem slots {z : ℂ} (hz : z.re ∈ Strip) :
    HasSum (fun τ => m τ * slot τ z) (D z) := by
  refine split _ _ ?_ ?_
  · exact ((s.half_moment.mul_right 3).mul_right _).of_norm_bounded (fun τ => s.term _ hz)
  · rw [show (m 0 : ℂ)*slot 0 z = m 0/z by simp [slot, div_eq_mul_inv]]
    refine (s.paired hz).congr_fun (fun τ => ?_)
    rw [s.even, slot, slot, ofReal_neg, neg_sq, mul_neg, neg_div]
    have e : ((τ:ℝ):ℂ)^2 + z^2 = (z-I*(τ:ℝ))*(z- -(I*(τ:ℝ))) := by
      linear_combination ((τ:ℝ):ℂ)^2 * I_sq
    rw [e]
    have := apart τ hz
    have hn := apart (-τ) hz
    rw [ofReal_neg, mul_neg] at hn
    rw [← mul_add, sub_neg_eq_add, ← add_assoc, sub_add_eq_add_sub, sub_add_cancel]
    field_simp
    ring

theorem poisson (x y : ℝ) (hx : x ∈ Strip) :
    HasSum (fun τ => m τ * (x / (x^2+(τ-y)^2))) (D (x+I*y)).re := by
  refine (reCLM.hasSum (s.slots (z := x+I*y) (by simpa using hx))).congr_fun (fun τ => ?_)
  simp only [reCLM_apply]
  rw [re_ofReal_mul, slot, show 1+(τ:ℂ)^2 = ((1+τ^2:ℝ):ℂ) by push_cast; rfl,
    sub_re, div_ofReal_re, inv_re, normSq_apply]
  congr 1; simp
  ring

theorem moment : Summable (fun τ => m τ / (1+τ^2)) := by
  simpa [div_eq_mul_inv] using (s.poisson 1 0 (by norm_num)).summable

variable {φ : ℝ → ℂ}

private theorem left (h : Test φ) :
    HasSum (fun τ => m τ * ((∫ t in Ioi (0:ℝ), exp (I*τ*t) * φ t) - I*τ/(1+(τ:ℂ)^2) * φ 0))
      (∫ v, D (Z v) * H φ v) := by
  have hz v : (Z v).re ∈ Strip := by norm_num [Z]
  refine h.series (f := fun τ z => m τ * slot τ z) (fun τ => ?_) (s.moment.mul_right 3)
    (fun τ v => s.term τ (hz v)) (fun v => s.slots (hz v))
  have hτ := h.pole_pos (w := I*τ) (by simp)
  simpa [slot,sub_eq_add_neg] using
    (hτ.add ((h.wave 0).const_mul (-(I*τ / (1+(τ:ℂ)^2))))).const_mul (m τ)

theorem read (h : Test φ) (h' : Test (fun t => φ (-t))) :
    HasSum (fun τ => m τ * laplace φ (I*τ))
      ((∫ v, D (Z v) * H φ v) + ∫ v, D (Z v) * H (fun t => φ (-t)) v) := by
  refine ((s.left h).add ((Equiv.neg ℝ).hasSum_iff.mpr (s.left h'))).congr_fun (fun τ => ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, s.even, ofReal_neg, neg_sq, neg_zero, mul_neg,
    neg_div, neg_mul]
  have e := integral_comp_neg_Ioi 0 (fun t : ℝ => exp (I*τ*t) * φ t)
  simp only [ofReal_neg, mul_neg, neg_zero] at e
  rw [e, laplace, ← integral_add_compl (s := Ioi 0) measurableSet_Ioi (h.laplace _), compl_Ioi]
  ring

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

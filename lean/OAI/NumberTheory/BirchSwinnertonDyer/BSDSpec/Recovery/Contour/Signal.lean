module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Lens

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

def pulse (B : ℝ) (H : FilterOp) (d Y : ℝ) (z : ℂ) :=
  exp (d * (z-I*Y)) * lens B H (z-I*Y)

theorem pulse_axis (B H d Y) (v : ℝ) :
    pulse B H d Y (I*v) = row B H d (v-Y) := by
  unfold pulse row kernel lens seed
  rw [← mul_sub, ← ofReal_sub, ← mul_assoc, mul_comm (d:ℂ) I]

variable {B : ℝ} {J : ℝ → ℂ} {H : FilterOp} (e : Enhance (B/8) 2 J H) (d Y : ℝ)
include e

open BSD.P1 BSD.P1.Interpolation

theorem pulse_gaussian :
    StripGaussian (1/2) Y (Real.exp |d| * (2 * Real.exp (1/4+(B/4)^2) / κ))
      (pulse B H d Y) where
  pos := by norm_num
  nonneg := by have := cap_pos; positivity
  analytic z _ := by
    have := lens_diff e
    exact (show Differentiable ℂ (pulse B H d Y) by unfold pulse; fun_prop).analyticAt _
  bound z hz := by
    rw [pulse, norm_mul, norm_exp]
    simp only [re_ofReal_mul,sub_re,I_mul_re,ofReal_im, neg_zero, sub_zero]
    have hd := le_abs_self (d*z.re)
    rw [abs_mul] at hd
    have hd' : d*z.re ≤ |d| := by nlinarith [abs_nonneg d]
    refine mul_le_mul (Real.exp_le_exp.mpr hd') (lens_bound e _
      (c := Real.exp (1/4+(B/4)^2 + -((z.im-Y)^2)/2) / κ) ?_)
      (norm_nonneg _) (by positivity) |>.trans_eq ?_
    -- uniform shifts cost exp((B/4)^2)
    · intro v hv
      rw [seed, norm_div, norm_real, Real.norm_of_nonneg cap_pos.le]
      refine div_le_div_of_nonneg_right ((K_norm (by simpa using hz)).trans ?_) cap_pos.le
      simp
      nlinarith [sq_nonneg (z.im-Y+2*v), (sq_abs v).symm,
          pow_le_pow_left₀ (abs_nonneg v) hv 2]
    · rw [Real.exp_add _ (-_/2)]
      ring

theorem pulse_fine : Fine (back (pulse B H d Y)) := by
  rw [back_eq]
  exact .of_decay (pulse_gaussian e d Y).decay (by norm_num)

theorem pulse_laplace (v : ℝ) :
    laplace (back (pulse B H d Y)) (I*v) = pulse B H d Y (I*v) := by
  rw [back_eq]
  exact (pulse_gaussian e d Y).imaginary v

theorem back_pulse (s : ℝ) :
    back (pulse B H d Y) s = exp (-I*Y*s) * wave B J (s-d) := by
  rw [← back_lens e, back, back, ← mul_div_assoc,
    ← integral_add_left_eq_self _ Y, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [pulse,ofReal_add,mul_add I,add_sub_cancel_left,
    ← mul_assoc, ← exp_add, ofReal_sub]
  ring_nf

theorem facts_impl (hB : 100 ≤ B) : KernelFacts B J H where
  norm v := by
    have hb : 0 < B := by linarith
    refine (lens_norm e hb (by simp)).trans ?_
    gcongr; norm_num
  lip := lens_lip e (by linarith)
  tail := lens_tail e hB
  integrable d := by simpa [Line,pulse_axis] using line_of_gaussian (pulse_gaussian e d 0)
  integrable_gamma d Y := by
    simpa [pulse_laplace e,pulse_axis,-ofReal_add] using
      (pulse_fine e d Y).gamma_limit.1.comp_add_left Y
  mass d := by simpa [pulse_axis,back] using back_pulse e d 0 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

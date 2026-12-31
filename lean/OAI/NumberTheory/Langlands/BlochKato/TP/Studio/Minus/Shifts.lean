module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Line
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shifts and inversion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Analysis.Langlands

open MeasureTheory Complex Filter
open Real (pi)

variable {a δ : ℝ} {f g : ℝ → ℂ}

private theorem vInt (hf : Rapid (tilt a δ) f) (h : 0 < δ) :
    Integrable (fun t => laplace f (vert a t)) :=
  LTBound.integrable (fun _ hz => (hf.bound 2).lt_decay h (by rw [hz]))

private def row (f : ℝ → ℂ) (x : ℝ) (z : ℂ) :=
  (2*(pi:ℂ))⁻¹ * exp (-(z*x)) * laplace f z

private theorem invert (hf : Rapid (tilt a δ) f) (h : 0 < δ) (x : ℝ) :
    ∫ t, row f x (vert a t) = f x := by
  have e : (fun t => row f x (vert a t)) = fun t : ℝ =>
      ((2*(pi:ℂ))⁻¹ * exp (-(a*x))) * (exp ((I * (-x:ℝ)) * t) • laplace f (vert a t)) := by
    funext t
    rw [row, smul_eq_mul, ← mul_assoc _ _ (laplace f _),
      mul_assoc _ (exp (-(a*x))) (exp _), ← exp_add, ofReal_neg]
    unfold vert
    ring_nf
  rw [e, integral_const_mul, ← laplace, ← angFT,
    vert_inversion (hf.li h le_rfl) (vInt hf h) hf.smooth.continuous, real_smul, smul_eq_mul,
    ofReal_mul, ofReal_ofNat, exp_neg]
  have np : (pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

theorem shifts (hf : Rapid (tilt a δ) f) (hg : Rapid (tilt a δ) g) (h : 0 < δ)
    {m : ℂ → ℂ} {c : ℕ → ℂ} {u : ℕ → ℝ}
    (sum : ∀ z : ℂ, z.re = a → HasSum (fun n => c n * exp (z * u n)) (m z))
    (eq : ∀ z : ℂ, z.re = a → laplace g z = m z * laplace f z)
    (x : ℝ) :
    HasSum (fun n => c n * f (x - u n)) (g x) := by
  let r t := row f x (vert a t)
  let s n z := c n * exp (z * u n)
  have mr : AEStronglyMeasurable r volume :=
    ((show Continuous (fun t => (2*(pi:ℂ))⁻¹ * exp (-(vert a t*x))) by
        unfold vert; fun_prop).aestronglyMeasurable).mul (vInt hf h).aestronglyMeasurable
  have ir : Integrable (fun t => ‖r t‖) := by
    simpa only [r,row,norm_mul,norm_exp,neg_re,mul_re,vert_re,ofReal_re,ofReal_im,mul_zero,
      sub_zero] using (vInt hf h).norm.const_mul (‖(2*(pi:ℂ))⁻¹‖ * Real.exp (-(a*x)))
  suffices HasSum (fun n => ∫ t, s n (vert a t) * r t)
      (∫ t, row g x (vert a t)) by
    rw [invert hg h] at this
    refine this.congr_fun (fun n => ?_)
    rw [← invert hf h (x - u n), ← integral_const_mul]
    congr 1
    funext t
    unfold r s row
    rw [ofReal_sub,mul_sub, neg_sub', sub_neg_eq_add, exp_add]
    ring
  refine hasSum_integral_of_dominated_convergence (fun n t => ‖s n a‖ * ‖r t‖)
    (fun n => (show Continuous (fun t => s n (vert a t)) by
      unfold s vert; fun_prop).aestronglyMeasurable.mul mr)
    (fun n => .of_forall (fun t => ?_))
    (.of_forall (fun t => ((sum a rfl).summable.norm).mul_right _)) ?_
    (.of_forall (fun t => ?_))
  · simp [s,norm_exp]
  · simp only [tsum_mul_right]
    exact ir.const_mul _
  · rw [show row g x (vert a t) = m (vert a t) * r t by
        unfold r row; rw [eq _ (vert_re ..)]; ring]
    exact (sum _ (vert_re ..)).mul_right _

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.FrameCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Mellin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel and its tail sign
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex MeasureTheory Set
open scoped ComplexOrder

def shape (x : ℝ) := Real.exp (-x) * (-2*x^4 + 16*x^3 - 53*x^2/2 + 5*x)

def term (x : ℝ) := Real.exp (1/2*x) * shape (rate * Real.exp x)

private theorem moment {u : ℂ} (hu : 0 < u.re) (n : ℕ) (c : ℂ) :
    HasMellin (fun x => c * ((x:ℂ)^n * Real.exp (-x))) u (c * Gamma (u+n)) := by
  let f : ℝ → ℂ := fun x => Real.exp (-x)
  have p : 0 < (u+n).re := by rw [add_re,natCast_re]; positivity
  have h : MellinConvergent f (u+n) := by
    simpa only [MellinConvergent,f,smul_eq_mul,mul_comm] using GammaIntegral_convergent p
  have e : mellin f (u+n) = Gamma (u+n) := by
    rw [Gamma_eq_integral p]
    simp only [mellin,f,GammaIntegral,smul_eq_mul,mul_comm]
  have ht := hasMellin_const_smul (MellinConvergent.cpow_smul.mpr h) c
  rw [mellin_cpow_smul,e] at ht
  simpa only [smul_eq_mul,cpow_natCast] using ht

private theorem add {f g : ℝ → ℂ} {u a b : ℂ} (hf : HasMellin f u a)
    (hg : HasMellin g u b) : HasMellin (fun x => f x + g x) u (a+b) := by
  simpa only [hf.2,hg.2] using hasMellin_add hf.1 hg.1

private theorem shapeMellin {u : ℂ} (hu : 0 < u.re) :
    HasMellin (fun x => (shape x : ℂ)) u
      (2 * (1-(u-1/2)^2) * u * (u-1) * Gamma u) := by
  convert add (moment hu 4 (-2)) (add (moment hu 3 16)
    (add (moment hu 2 (-53/2)) (moment hu 1 5))) using 1
  · funext x; unfold shape; push_cast; ring
  · have g (v : ℂ) (hv : 0 < v.re) := Gamma_add_one _ (ne_zero_of_re_pos hv)
    push_cast
    rw [show u + 4 = u+3+1 by ring, show u+3 = u+2+1 by ring, show u+2=u+1+1 by ring,
      g, g, g, g u hu]
    · ring
    all_goals simp only [add_re,one_re]; positivity

theorem termLT {z : ℂ} (hz : 0 < z.re) :
    HasLT (fun x => (term x : ℂ)) z (kernel z) := by
  let f : ℝ → ℂ := fun x => shape x
  have hm : HasMellin (fun x => f (rate*x)) ((z+1/2)/(1:ℝ)) (kernel z) := by
    rw [ofReal_one,div_one,add_comm z]
    have h := shapeMellin (u := 1/2 + z) (by rw [add_re]; norm_num; positivity)
    refine ⟨(MellinConvergent.comp_mul_left rate_pos).mpr h.1, ?_⟩
    rw [mellin_comp_mul_left f _ rate_pos, h.2, kernel, smul_eq_mul]
    ring
  simpa only [ofReal_one,one_mul,f,term,ofReal_mul,ofReal_exp,ofReal_div,ofReal_ofNat] using
    HasLT.ofMellin (by norm_num) _ hm

private theorem shape_sign {x : ℝ} (hx : 6 ≤ x) : shape x ≤ 0 := by
  unfold shape
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have : 0 ≤ x-6 := sub_nonneg.mpr hx
  have h : 0 ≤ (x-6)^4 + 16*(x-6)^3 + 341*(x-6)^2/4 + 313*(x-6)/2 + 30 := by positivity
  linear_combination 2*h

theorem term_sign {x : ℝ} (hx : 0.54 ≤ x) : term x ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (shape_sign ?_)
  have hr : 3.6 ≤ rate := by
    rw [rate, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    have h : Real.sqrt 3 ≤ 1.74 := by
      rw [Real.sqrt_le_iff]; norm_num
    linarith [Real.pi_gt_d2]
  exact le_trans (by norm_num) (mul_le_mul hr
    ((Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.54)).trans
      (Real.exp_le_exp.mpr hx)) (by positivity) rate_pos.le)

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

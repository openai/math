module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Haze
public import OAI.NumberTheory.Langlands.Normal.Gaussian

/-!
# Strike bound
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Probability.Langlands

open Normal MeasureTheory

lemma chance_tail (k : ℝ) : chance k = tail k := by
  rw [chance, bell, one_pow, Real.toNNReal_one, gaussian_Ioi]

lemma lip {k : ℝ} (hk : 1 ≤ k) : Lip k (2*k) := by
  have tk := (tail_pos k).le
  have ck : call k ≤ tail k :=
    (call_le_tail (by linarith)).trans (div_le_self tk hk)
  refine ⟨by linarith,?_,?_⟩
  · rw [chance_tail, callPayoff,bell,one_pow,Real.toNNReal_one,gaussian_call]
    exact (call_strictAnti.antitone (by linarith : k ≤ 2*k)).trans
      (ck.trans (le_mul_of_one_le_left tk (by linarith)))
  · intro d hd
    rw [chance_tail, chance_tail, tail_sub]
    calc
      _ ≤ ∫ _ in k..k+d, density k := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (integrable_density.intervalIntegrable) intervalIntegrable_const (fun x hx => ?_)
        have xk := hx.1
        unfold density
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_assoc]
        unfold call at ck
        apply mul_le_mul_of_nonneg_left _ hd
        nlinarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

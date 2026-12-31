module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.Probability.Langlands.CallConvolution

/-!
# Tensoring and profits
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Probability.Langlands

open MeasureTheory

variable {R : Arith}

lemma Neutral.slope_dirac [Coherent R] {A : R.Bundle} (n : A.Neutral) :
    A.slope = ENNReal.ofReal A.rank • Measure.dirac 0 := by
  have hn : A.degree.hn = 0 :=
    Degree.Neutral.hn_eq_zero ⟨n.nonpos, by simp [n.deg]⟩
  unfold slope Bundle.hn
  rw [hn, Score.law_zero, Sb.rk_top]; rfl

section Tensor
variable [Compatible R]

lemma profit_tensor (A B : R.Bundle) (t : ℝ) :
    (A.tensor B).degree.profit t = ∫ y, A.degree.profit (t - y) ∂B.slope := by
  rw [Degree.profit_eq_callPayoff]
  change callPayoff (A.tensor B).slope _ = _
  rw [Compatible.convolution, callPayoff_conv A.degree.hn_l1 B.degree.hn_l1]
  simp only [Degree.profit_eq_callPayoff]

lemma Neutral.profit_tensor_right {B : R.Bundle} (n : B.Neutral) (A : R.Bundle) (t : ℝ) :
    (A.tensor B).degree.profit t = B.rank * A.degree.profit t := by
  rw [profit_tensor, n.slope_dirac, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (show 0 ≤ B.rank from R.rank_nonneg _), sub_zero, smul_eq_mul]

lemma profit_tensor_comm (A B : R.Bundle) (t : ℝ) :
    (A.tensor B).degree.profit t = (B.tensor A).degree.profit t := by
  rw [Degree.profit_eq_callPayoff, Degree.profit_eq_callPayoff]
  change callPayoff (A.tensor B).slope _ = callPayoff (B.tensor A).slope _
  rw [Compatible.convolution, Compatible.convolution, Measure.conv_comm]

lemma Neutral.profit_tensor_left {A : R.Bundle} (n : A.Neutral) (B : R.Bundle) (t : ℝ) :
    (A.tensor B).degree.profit t = A.rank * B.degree.profit t := by
  rw [profit_tensor_comm, n.profit_tensor_right]


lemma profit_tensor_le (A B : R.Bundle) (s t : ℝ) :
    (A.tensor B).degree.profit (s+t) ≤
      B.rank * A.degree.profit s + A.rank * B.degree.profit t := by
  have i : Integrable (fun y : ℝ => max (y - t) 0) B.slope :=
    (B.degree.hn_l1.sub (integrable_const t)).sup (integrable_const 0)
  have m : B.slope.real Set.univ = B.rank := by
    rw [slope, Score.law_real_univ, Sb.rk_top]
    rfl
  calc
    _ = ∫ y, A.degree.profit (s+t-y) ∂B.slope := profit_tensor ..
    _ ≤ ∫ y, A.degree.profit s + A.rank * max (y - t) 0 ∂B.slope := by
      refine integral_mono ?_ ((integrable_const _).add (i.const_mul _)) (fun y => ?_)
      · simp only [Degree.profit_eq_callPayoff]
        exact integrable_callPayoff_sub A.degree.hn_l1 B.degree.hn_l1 _
      · dsimp
        rcases le_total t y with h|h
        · rw [max_eq_left (by linarith), mul_comm]
          have e := A.degree.profit_sub_le (show s+t-y ≤ s by linarith)
          rw [show s-(s+t-y) = y-t by ring, Sb.rk_top] at e
          exact sub_le_iff_le_add'.mp e
        · rw [max_eq_right (by linarith), mul_zero, add_zero]
          exact A.degree.profit_antitone (by linarith)
    _ = _ := by
      rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, integral_const,
        m, smul_eq_mul, B.degree.profit_eq_callPayoff]
      rfl

end Tensor


variable [Coherent R] {A B C : R.Bundle}
variable {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}

lemma profit_le_of_short (hi : ∀ U, B.d (i.push U) ≤ A.d U) (hp : B.Integral C p)
    (m : i.Monic) (e : ExactA i p) (t : ℝ) :
    B.degree.profit t ≤ A.degree.profit t + C.degree.profit t := by
  refine B.degree.profit_le fun X => ?_
  have h := hp.net_exchange t X ⊥
  rw [Degree.net_bot, add_zero, Mor.pull_bot, sup_bot_eq,
    ← e.range, ← Mor.push_pull] at h
  rw [EReal.coe_add, add_comm]
  refine h.trans (add_le_add (C.degree.net_le_profit t _) (le_trans ?_
    (A.degree.net_le_profit t (i.pull X))))
  have r : rk (i.push (i.pull X)) = rk (i.pull X) := (len R.G).sb_push_monic m _
  rw [Degree.net, Degree.net, sub_eq_add_neg, sub_eq_add_neg, r]
  exact add_le_add (hi _) le_rfl

lemma SES.profit_le (h : SES A B C i p) (t : ℝ) :
    B.degree.profit t ≤ A.degree.profit t + C.degree.profit t :=
  profit_le_of_short (fun U => (h.d_push U).le) h.integral_out h.short.monic h.short.exact t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

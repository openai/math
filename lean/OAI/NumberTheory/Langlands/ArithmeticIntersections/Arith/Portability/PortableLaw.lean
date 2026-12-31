module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Loss
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Portable: dictionary: semistable and minimality

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Probability.Langlands


open _root_.MeasureTheory

variable {R : Arith} [Coherent R] (A : R.Bundle)

theorem integrable_loss (c : ℝ) :
    (Integrable (fun s => max (s - c) 0) A.slope) ∧
    (Integrable (fun s => max (c - s) 0) A.slope) := by
  have h : Integrable id A.slope := A.degree.hn_l1
  exact ⟨(h.sub (integrable_const _)).sup (integrable_const _),
    ((integrable_const _).sub h).sup (integrable_const _)⟩

theorem semistable_iff (c : ℝ) :
    Semistable A c ↔ A.slope = A.rank.toNNReal • Measure.dirac c := by
  have r : 0 ≤ A.rank := (len _).nonneg A.gen
  constructor
  · intro h
    rw [Bundle.slope,h.hn,Score.law_constant,Sb.rk_top]
    rfl
  intro h
  constructor
  · rw [← mean A, Score.mean]
    change (∫ s, s ∂A.slope) = _
    rw [h, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
      Real.coe_toNNReal _ r, smul_eq_mul, mul_comm]
  · intro X
    have paid : A.degree.profit c = 0 := by
      rw [Degree.profit_eq_callPayoff]
      change callPayoff A.slope _ = _
      rw [h]
      simp [callPayoff]
    have le := A.degree.net_le_profit c X
    rw [paid, Degree.net, Bundle.degree_apply] at le
    rw [← EReal.sub_add_cancel (b := c * rk X) (a := A.d X)]
    exact (add_le_add_left le _).trans (by simp)

theorem neutral_iff :
    A.Neutral ↔ A.slope = A.rank.toNNReal • Measure.dirac 0 := by
  rw [← semistable_iff]
  refine ⟨?_, Semistable.neutral⟩
  rintro ⟨d,h⟩
  exact ⟨d.trans (zero_mul _).symm, fun x => by simpa using h x⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

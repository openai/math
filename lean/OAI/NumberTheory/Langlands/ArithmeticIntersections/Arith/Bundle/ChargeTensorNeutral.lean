module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.Degree.PairTensorLaw
public import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Consequences of the ambient charge tensor law

Including cylinder lifting of optimizers with neutral spectator,
and rationality on rectangles.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open MeasureTheory
open scoped Ac

variable {R : Arith} [ChargeTensorAPI] [Ambient R] (A B : R.Bundle)

lemma pairTensorLaw :
    Degree.PairTensorLaw A.degree B.degree (A.tensor B).degree (Sb.pair A.gen B.gen) :=
  ⟨ChargeTensorAPI.convolution A B⟩

lemma conv_bonus (J : CutTilt A.Cut) (K : CutTilt B.Cut) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree +
        (K.refMap (tLeft A.gen).sub).degree).hn.law =
      (A.degree + J.degree).hn.law ∗ (B.degree + K.degree).hn.law :=
  (((A.pairTensorLaw B).bonus_left J).bonus_right K).conv

lemma capacity_tensor_le (J : CutTilt A.Cut) (X : A.Cut) (Y : B.Cut) (u : ℝ)
    {w : ℝ} (h : B.degree.capacity Y w = 0) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges).capacity (X.tensor Y) u ≤
      (A.degree + J.charges).capacity X (u-w) * rk Y := by
  have := ((A.pairTensorLaw B).charges_left J).capacity_rect_le X Y (u-w) w
  rw [sub_add_cancel, h, mul_zero, add_zero] at this
  rw [Sb.tensor_eq_inf]
  exact this

lemma rational_tensor_iff (X : A.Cut) (Y : B.Cut) (hx : 0 < rk X) (hy : 0 < rk Y) :
    (A.tensor B).Rational (X.tensor Y) ↔ A.Rational X ∧ B.Rational Y := by
  refine ⟨fun h => ?_, fun h => h.1.tensor h.2⟩
  rw [Sb.tensor_eq_inf, ← d_ne_bot, ← degree_apply] at h
  rw [← d_ne_bot, ← d_ne_bot, ← degree_apply, ← degree_apply]
  refine ⟨(A.pairTensorLaw B).ne_bot_left hy h, (A.pairTensorLaw B).swap.ne_bot_left hx ?_⟩
  rw [IndepPair.swap_rect]
  exact h

lemma d_tensor_all (X : A.Cut) (Y : B.Cut) :
    (A.tensor B).d (X.tensor Y) = A.d X * ↑(rk Y) + B.d Y * ↑(rk X) := by
  rcases (bot_le (a := X)).eq_or_lt with he | he
  · rw [← he, Sb.bot_tensor, d_bot]
    simp
  have hx : 0 < rk X := by simpa only [rk_bot] using rk_strictMono he
  rcases (bot_le (a := Y)).eq_or_lt with he | he
  · rw [← he, Sb.tensor_bot, d_bot]
    simp
  have hy : 0 < rk Y := by simpa only [rk_bot] using rk_strictMono he
  by_cases h : A.Rational X ∧ B.Rational Y
  · exact d_tensor h.1 h.2
  rw [d_eq_bot.mpr ((A.rational_tensor_iff B X Y hx hy).not.mpr h)]
  rcases not_and_or.mp h with h | h
  · rw [d_eq_bot.mpr h, EReal.bot_mul_coe_of_pos hy, EReal.bot_add]
  · rw [d_eq_bot.mpr h, EReal.bot_mul_coe_of_pos hx, EReal.add_bot]

namespace Neutral

variable {A B}

lemma d_tRight (h : B.Neutral) (A : R.Bundle) (X : A.Cut) :
    (A.tensor B).d ((tRight B.gen).sub X) = (B.rank : EReal) * A.d X := by
  rw [← Sb.tensor_top, d_tensor_all, d_top, h.deg, Sb.rk_top, EReal.coe_zero, zero_mul, add_zero]
  exact mul_comm ..

lemma d_tLeft (h : A.Neutral) (B : R.Bundle) (Y : B.Cut) :
    (A.tensor B).d ((tLeft A.gen).sub Y) = (A.rank : EReal) * B.d Y := by
  rw [← Sb.top_tensor, d_tensor_all, d_top, h.deg, Sb.rk_top, EReal.coe_zero, zero_mul, zero_add]
  exact mul_comm ..

lemma bonusMap_tRight (h : B.Neutral) (A : R.Bundle) (J : CutTilt A.Cut) :
    Degree.CapacityMap (A.degree + J.degree)
      ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree)
      (Sb.pair A.gen B.gen).leftHom :=
  ((A.pairTensorLaw B).bonus_left J).capacityMap_left h.total_zero h.profit_zero

lemma bonusMap_tLeft (h : A.Neutral) (B : R.Bundle) (J : CutTilt B.Cut) :
    Degree.CapacityMap (B.degree + J.degree)
      ((A.tensor B).degree + (J.refMap (tLeft A.gen).sub).degree)
      (Sb.pair A.gen B.gen).rightHom :=
  ((A.pairTensorLaw B).bonus_right J).capacityMap_right h.total_zero h.profit_zero

lemma profit_bonus_tRight (h : B.Neutral) (A : R.Bundle) (J : CutTilt A.Cut) (t : ℝ) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree).profit t =
      B.rank * (A.degree + J.degree).profit t := by
  rw [(h.bonusMap_tRight A J).profit, IndepPair.leftHom_scale, Sb.rk_top]
  rfl

lemma ge_bonus_tRight (h : B.Neutral) (A : R.Bundle) (J : CutTilt A.Cut) (t : ℝ) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree).hn.ge t =
      (tRight B.gen).sub ((A.degree + J.degree).hn.ge t) :=
  (h.bonusMap_tRight A J).ge t

lemma profit_bonus_tLeft (h : A.Neutral) (B : R.Bundle) (J : CutTilt B.Cut) (t : ℝ) :
    ((A.tensor B).degree + (J.refMap (tLeft A.gen).sub).degree).profit t =
      A.rank * (B.degree + J.degree).profit t := by
  rw [(h.bonusMap_tLeft B J).profit, IndepPair.rightHom_scale, Sb.rk_top]
  rfl

lemma ge_bonus_tLeft (h : A.Neutral) (B : R.Bundle) (J : CutTilt B.Cut) (t : ℝ) :
    ((A.tensor B).degree + (J.refMap (tLeft A.gen).sub).degree).hn.ge t =
      (tLeft A.gen).sub ((B.degree + J.degree).hn.ge t) :=
  (h.bonusMap_tLeft B J).ge t

end Neutral
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

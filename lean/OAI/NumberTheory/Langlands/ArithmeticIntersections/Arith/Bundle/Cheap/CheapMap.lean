module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
public import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Mapping cheap families by integral arrows and tensor cylinders
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter
open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X : ℝ → A.Cut} {Y : ℝ → B.Cut}
    {f : Mor A.gen B.gen}

lemma Cheap.map (hx : A.Cheap X) (g : A.Cut → B.Cut) {r : ℝ} (hr : 0 ≤ r)
    (gd : ∀ U, A.Rational U → A.d U * ↑r ≤ B.d (g U))
    (hl : ∀ U V, dist (g U) (g V) ≤ r * dist U V) :
    B.Cheap (fun n => g (X n)) := by
  intro ε hε
  let δ := ε/(1+r)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : r * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le).trans
      (mul_div_cancel₀ _ (by positivity)).le
  filter_upwards [hx δ hδ] with n hn
  obtain ⟨U,hU,hu⟩ := hn
  refine ⟨g U, (hl ..).trans ((mul_le_mul_of_nonneg_left hU hr).trans hd), ?_⟩
  have ru := d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hu).ne'
  apply le_trans _ (gd U ru)
  rw [ru.d_eq] at hu ⊢
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact le_trans (by linarith only [hd]) (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mp hu) hr)

lemma Cheap.push (hx : A.Cheap X) (ha : A.Neutral) (hf : A.Integral B f) :
    B.Cheap (fun n => f.push (X n)) := by
  apply hx.map _ zero_le_one
  · intro U _
    have h := hf.exchange U ⊥
    rw [d_bot, sup_bot_eq, add_zero] at h
    rw [EReal.coe_one, mul_one]
    exact h.trans (add_le_of_nonpos_right (ha.nonpos _))
  · intro U V
    rw [one_mul]
    exact f.dist_push_le U V

lemma Cheap.pull (hy : B.Cheap Y) (ha : A.Neutral) (hb : B.Neutral) (hf : A.Integral B f) :
    A.Cheap (fun n => f.pull (Y n)) := by
  apply hy.map _ zero_le_one
  · intro U _
    have h := hf.exchange ⊤ U
    rw [d_top, ha.deg, EReal.coe_zero, zero_add, top_inf_eq] at h
    rw [EReal.coe_one, mul_one]
    exact h.trans (add_le_of_nonpos_left (hb.nonpos _))
  · intro U V
    rw [one_mul]
    exact f.dist_pull_le U V

lemma Cheap.tRight (hx : A.Cheap X) (hb : B.Neutral) :
    (A.tensor B).Cheap (fun n => (tRight B.gen).sub (X n)) := by
  let g := (Sb.pair A.gen B.gen).leftHom' (by rw [Sb.rk_top]; exact R.rank_nonneg _)
  apply hx.map _ g.scale_nonneg
  · intro U hu
    rw [← Sb.tensor_top, d_tensor hu B.rational_top, d_top, hb.deg, EReal.coe_zero,
      zero_mul, add_zero]
    exact le_rfl
  · intro U V
    exact (g.rdist_apply U V).le

lemma Cheap.tLeft (hy : B.Cheap Y) (ha : A.Neutral) :
    (A.tensor B).Cheap (fun n => (tLeft A.gen).sub (Y n)) := by
  let g := (Sb.pair A.gen B.gen).rightHom' (by rw [Sb.rk_top]; exact R.rank_nonneg _)
  apply hy.map _ g.scale_nonneg
  · intro U hu
    rw [← Sb.top_tensor, d_tensor A.rational_top hu, d_top, ha.deg, EReal.coe_zero,
      zero_mul, zero_add]
    exact le_rfl
  · intro U V
    exact (g.rdist_apply U V).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

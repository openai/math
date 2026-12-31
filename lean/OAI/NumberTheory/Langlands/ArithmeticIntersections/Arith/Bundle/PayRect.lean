module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayExact
public import OAI.NumberTheory.Langlands.PayTensor
public import OAI.NumberTheory.Langlands.SatTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Tensor rectangles

Upside estimate on an interval `[x × z, y × z]`.
Rather than repeatedly slicing degrees, we can pass to actual
subbundles and their quotients along the walls of the rectangle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

section
variable {R : Arith} [Coherent R] {A B C : R.Bundle}

variable {x y : A.Cut} {z : B.Cut}

theorem paid_iff : A.degree.Paid x ↔ A.Rational x :=
  d_ne_bot

theorem paid_tensor (hx : A.degree.Paid x) (hz : B.degree.Paid z) :
    (A.tensor B).degree.Paid (x.tensor z) :=
  paid_iff.mpr ((paid_iff.mp hx).tensor (paid_iff.mp hz))

theorem val_tensor (hx : A.degree.Paid x) (hz : B.degree.Paid z) :
    ((A.tensor B).degree (x.tensor z)).toReal =
      (A.degree x).toReal * rk z + (B.degree z).toReal * rk x := by
  have e : (A.tensor B).degree (x.tensor z) =
      A.degree x * ↑(rk z) + B.degree z * ↑(rk x) :=
    d_tensor (paid_iff.mp hx) (paid_iff.mp hz)
  rw [e, ← A.degree.coe_of_ne_bot hx, ← B.degree.coe_of_ne_bot hz,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe,
    EReal.toReal_coe]

theorem gain_tensor (hx : A.degree.Paid x) (hz : B.degree.Paid z) (s t : ℝ) :
    (A.tensor B).degree.gain (s+t) (x.tensor z) =
      rk z * A.degree.gain s x + rk x * B.degree.gain t z := by
  unfold Degree.gain
  rw [Sb.rk_tensor, val_tensor hx hz]
  ring

end

variable {R : Arith} [Compatible R] {A B : R.Bundle}

/-- First quotient out a subbundle on the left. -/
private theorem upside_suffix_aux {S Q : R.Bundle} {i p} (h : SES S A Q i p)
    (B : R.Bundle) (s t : ℝ) :
    (A.tensor B).degree.upside (Sb.tensor p.ker ⊤) ⊤ (s+t) ≤
      rk (⊤ : B.Cut) * A.degree.upside p.ker ⊤ s +
      (rk (⊤ : A.Cut) - rk p.ker) * B.degree.upside ⊥ ⊤ t := by
  have he : (p ▷ₐ B.gen).ker = Sb.tensor p.ker ⊤ := by
    rw [← (h.right B).short.exact.range, ← h.short.exact.range]
    rw [Mor.range_tensor, (Mor.IsIso.aid _).epic.range]
  have h₀ := h.feed_out.upside Q.degree.paid_bot (v := ⊤) bot_le s
  have hr := h.feed_out.rank_diff Q.degree.paid_bot Q.degree.paid_top
  have h₁ := (h.right B).feed_out.upside (Q.tensor B).degree.paid_bot (v := ⊤) bot_le (s+t)
  rw [Mor.pull_bot, Mor.pull_top] at h₀ hr h₁
  rw [he] at h₁
  rw [h₁, h₀, hr, rk_bot, sub_zero]
  exact Degree.upside_of_convolution (Compatible.convolution Q B) s t

private theorem upside_suffix {x : A.Cut} (hx : A.degree.Paid x)
    (B : R.Bundle) (s t : ℝ) :
    (A.tensor B).degree.upside (x.tensor ⊤) ⊤ (s+t) ≤
      rk (⊤ : B.Cut) * A.degree.upside x ⊤ s +
      (rk (⊤ : A.Cut) - rk x) * B.degree.upside ⊥ ⊤ t := by
  have h := upside_suffix_aux (paid_iff.mp hx).ses B s t
  rwa [Sb.ker_proj] at h

private theorem upside_span_aux {S Q : R.Bundle} {i p} (h : SES S A Q i p)
    {x : A.Cut} (hx : A.degree.Paid x) (hxy : x ≤ i.range)
    (B : R.Bundle) (s t : ℝ) :
    (A.tensor B).degree.upside (x.tensor ⊤) (i.range.tensor ⊤) (s+t) ≤
      rk (⊤ : B.Cut) * A.degree.upside x i.range s +
      (rk i.range - rk x) * B.degree.upside ⊥ ⊤ t := by
  let u := i.pull x
  have e : i.push u = x := by rw [Mor.push_pull, inf_eq_left.mpr hxy]
  have hu := h.feed_in.paid.mp (e.symm ▸ hx)
  have h₀ := h.feed_in.upside hu le_top s
  have hr := h.feed_in.rank_diff hu S.degree.paid_top
  have h₁ := (h.right B).feed_in.upside (paid_tensor hu B.degree.paid_top)
    le_top (s+t)
  rw [e, Mor.push_top] at h₀ hr
  rw [Sb.push_tensor, e, Mor.aid_push, Mor.push_top, Mor.range_tensor,
    (Mor.IsIso.aid _).epic.range] at h₁
  rw [h₁, h₀, hr]
  exact upside_suffix hu _ _ _

variable {x y : A.Cut}

/-- Next, inside a subbundle on the left. -/
private theorem upside_span (hx : A.degree.Paid x) (hy : A.degree.Paid y)
    (hxy : x ≤ y) (B : R.Bundle) (s t : ℝ) :
    (A.tensor B).degree.upside (x.tensor ⊤) (y.tensor ⊤) (s+t) ≤
      rk (⊤ : B.Cut) * A.degree.upside x y s +
      (rk y - rk x) * B.degree.upside ⊥ ⊤ t := by
  have h := upside_span_aux (paid_iff.mp hy).ses hx
    (by rwa [Sb.range_incl]) B s t
  rwa [Sb.range_incl] at h

private theorem upside_rect_aux {S Q : R.Bundle} {i p} (h : SES S B Q i p)
    (hx : A.degree.Paid x) (hy : A.degree.Paid y) (hxy : x ≤ y) (s t : ℝ) :
    (A.tensor B).degree.upside (x.tensor i.range) (y.tensor i.range) (s+t) ≤
      rk i.range * A.degree.upside x y s +
      (rk y - rk x) * B.degree.upside ⊥ i.range t := by
  have h₀ := h.feed_in.upside S.degree.paid_bot (v := ⊤) bot_le t
  have hr := h.feed_in.rank_diff S.degree.paid_bot S.degree.paid_top
  have h₁ := (h.left A).feed_in.upside (paid_tensor hx S.degree.paid_top)
    (Sb.tensor_mono hxy le_rfl) (s+t)
  rw [Mor.push_bot, Mor.push_top] at h₀ hr
  simp only [rk_bot, sub_zero] at hr
  rw [Sb.push_tensor, Sb.push_tensor, Mor.aid_push, Mor.aid_push, Mor.push_top] at h₁
  rw [h₁, h₀, hr]
  exact upside_span hx hy hxy _ _ _

variable {z : B.Cut}

/-- Finally inside subbundles on both sides. -/
theorem upside_rect (hx : A.degree.Paid x) (hy : A.degree.Paid y) (hz : B.degree.Paid z)
    (hxy : x ≤ y) (s t : ℝ) :
    (A.tensor B).degree.upside (x.tensor z) (y.tensor z) (s+t) ≤
      rk z * A.degree.upside x y s +
      (rk y - rk x) * B.degree.upside ⊥ z t := by
  have h := upside_rect_aux (paid_iff.mp hz).ses hx hy hxy s t
  rwa [Sb.range_incl] at h

theorem upside_tensor (hx : A.degree.Paid x) (hz : B.degree.Paid z) (s t : ℝ) :
    (A.tensor B).degree.upside ⊥ (x.tensor z) (s+t) ≤
      rk z * A.degree.upside ⊥ x s + rk x * B.degree.upside ⊥ z t := by
  have h := upside_rect A.degree.paid_bot hx hz bot_le s t
  rwa [Sb.bot_tensor, rk_bot, sub_zero] at h

theorem downside_tensor (hx : A.degree.Paid x) (hz : B.degree.Paid z) (s t : ℝ) :
    (A.tensor B).degree.downside ⊥ (x.tensor z) (s+t) ≤
      rk z * A.degree.downside ⊥ x s + rk x * B.degree.downside ⊥ z t := by
  simp only [Degree.downside_eq_upside, Degree.gain_bot, add_zero, gain_tensor hx hz]
  linarith only [upside_tensor hx hz s t]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

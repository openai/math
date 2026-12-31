module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Cut degrees under budgeted arrows
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen} {D : R.Twist}


namespace Budget

theorem rational_push (hf : A.Budget B f D) {X : A.Cut} (hx : A.Rational X) :
    B.Rational (f.push X) := by
  have h := hx.push _ hf.lift
  rw [hf.map_lift, rational_twist] at h
  exact h

theorem rational_pull (hf : A.Budget B f D) {Y : B.Cut} (hy : B.Rational Y) :
    A.Rational (f.pull Y) := by
  have h := ((B.rational_twist D Y).mpr hy).pull A hf.lift
  rw [hf.map_lift] at h
  exact h

theorem rational_range (hf : A.Budget B f D) : B.Rational f.range := by
  rw [← f.push_top]
  exact hf.rational_push A.rational_top

theorem rational_ker (hf : A.Budget B f D) : A.Rational f.ker := by
  rw [← f.pull_bot]
  exact hf.rational_pull B.rational_bot

theorem d_push (hf : A.Budget B f D) (X : A.Cut) :
    A.d X ≤ B.d (f.push X) + (D.deg * R.rank (f.push X).obj : ℝ) + A.d (X ⊓ f.ker) := by
  have h := Integral.exchange hf X ⊥
  rw [d_bot, add_zero, sup_bot_eq, Mor.pull_bot, d_twist] at h
  exact h

theorem neg_d_ker (hf : A.Budget B f D) (ha : A.Neutral) (hb : B.Neutral) :
    - A.d f.ker ≤ (D.deg * R.rank f.range.obj : ℝ) := by
  have h := hf.d_push ⊤
  rw [d_top, ha.deg, EReal.coe_zero, Mor.push_top, top_inf_eq] at h
  have k := h.trans (add_le_add (add_le_add (hb.nonpos _) le_rfl) le_rfl)
  rw [zero_add, hf.rational_ker.d_eq, ← EReal.coe_add] at k

  rw [hf.rational_ker.d_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact neg_le_iff_add_nonneg.mpr (by simpa only [add_comm, EReal.coe_nonneg] using k)

end Budget

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

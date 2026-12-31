module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts

/-!
## Depth bounds applied to subcuts

On an isogeny with lower/upper depth bounds, loss on transporting any rational
cut (or quotient) is bounded below/above by weighted depth times rank.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}
variable {f : Mor A.obj B.obj} {d : ℝ}

section Rational

variable (x : A.Rational X) (y : B.Rational Y) (hf : (R.η.map f).IsIso)
variable (e : (A.map B f).pull Y = X) (hd : 0 ≤ d)
include x y hf e hd

lemma CapturesLoss.sub_upper (h : v.CapturesLoss f d) :
    (B.d Y).toReal - (A.d X).toReal ≤ v.weight * d * R.rank X.obj := by
  rw [← x.deg_sub, ← y.deg_sub, ← x.rank_sub, x.subbundle.rank_eq_rk]
  exact ((x.tailLE_sub y v hf e).capturesLoss h hd).loss_upper hd

lemma VanishesTo.sub_lower (h : v.VanishesTo f d) :
    v.weight * d * R.rank X.obj ≤ (B.d Y).toReal - (A.d X).toReal := by
  rw [← x.deg_sub, ← y.deg_sub, ← x.rank_sub, x.subbundle.rank_eq_rk]
  exact (x.vanishesTo_sub y e.ge h).loss_lower (x.tailLE_sub y v hf e).left hd

lemma CapturesLoss.quot_upper (h : v.CapturesLoss f d) :
    B.deg - (B.d Y).toReal - (A.deg - (A.d X).toReal) ≤ v.weight * d * (A.rank - R.rank X.obj) := by
  rw [← x.deg_quot, ← y.deg_quot, ← x.rank_quot, x.quotBundle.rank_eq_rk]
  exact ((x.tailLE_quot y v hf e).capturesLoss h hd).loss_upper hd

lemma VanishesTo.quot_lower (h : v.VanishesTo f d) :
    v.weight * d * (A.rank - R.rank X.obj) ≤ B.deg - (B.d Y).toReal - (A.deg - (A.d X).toReal) := by
  rw [← x.deg_quot, ← y.deg_quot, ← x.rank_quot, x.quotBundle.rank_eq_rk]
  exact (x.vanishesTo_quot y e.ge h).loss_lower (x.tailLE_quot y v hf e).left hd

end Rational

variable (hf : (R.η.map f).IsIso) (e : (A.map B f).pull Y = X) (hd : 0 ≤ d)
include hf e hd

lemma CapturesLoss.d_le (h : v.CapturesLoss f d) :
    B.d Y ≤ A.d X + (↑(v.weight * d * R.rank X.obj) : EReal) := by
  by_cases y : B.Rational Y
  · have x : A.Rational X := e ▸ y.pull A f
    have bd := sub_le_iff_le_add'.mp (h.sub_upper x y hf e hd)
    rw [x.d_eq, y.d_eq] at *
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [Bundle.d_eq_bot.mpr y]
  exact bot_le

lemma VanishesTo.le_d (h : v.VanishesTo f d) :
    A.d X + (↑(v.weight * d * R.rank X.obj) : EReal) ≤ B.d Y := by
  by_cases x : A.Rational X
  · have push : (A.map B f).push X = Y := by
      rw [← e]
      exact ((Bundle.map_genIso_iff A B f).mpr hf).epic.push_pull _
    have y := x.push B f
    rw [push] at y
    have bd := le_sub_iff_add_le'.mp (h.sub_lower x y hf e hd)
    rw [x.d_eq, y.d_eq] at *
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [Bundle.d_eq_bot.mpr x, EReal.bot_add]
  exact bot_le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

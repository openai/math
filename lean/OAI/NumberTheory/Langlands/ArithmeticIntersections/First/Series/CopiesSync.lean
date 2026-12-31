module

public import OAI.NumberTheory.Langlands.RankHom.Sync
public import OAI.NumberTheory.Langlands.CopiesBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series.SeriesShear

/-!
# Amplification of billed slopes
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series

open scoped Ac

variable {I : Type*} [Finite I] {J : Type} {n : J → ℝ} (R : AR n)
    {X Y : R.C} (S : Series I X Y)

local notation "rep" => up (S.map R.gen)
local notation "λₛ" => RankHom.scale rep

private theorem d_rep (x) : R.d Y (rep x) = λₛ * R.d X x := by
  rw [d_up, scale, EReal.nsmul_eq_mul]
  norm_cast

private theorem detects_of (D : Degree (Sb (R.gen X))) (E : Degree (Sb (R.gen Y)))
    (hd : ∀ x, E (rep x) = λₛ * D x)
    (he : ∀ e : IsoA Y Y, (∀ x, (R.gen.iso e).rankHom (rep x) = rep x) →
      ∀ y, E ((R.gen.iso e).rankHom y) = E y) :
    (rep).Detects D E :=
  ⟨hd, fun y hy => S.range_up_of_invariant R.gen y (fun e hv => hy _ rfl (he e hv) hv)⟩

public theorem detects : (rep).Detects (R.degree X) (R.degree Y) :=
  S.detects_of R _ _ (S.d_rep R) (fun e _ => R.d_iso e)

public theorem detects_bill {f : Score (Sb (R.gen X))} (hf : f.Bounded)
    {D : Degree (Sb (R.gen X))} {E : Degree (Sb (R.gen Y))} {v : J} {a : ℝ}
    (hD : ∀ x, D x = R.d X x + ↑(n v * (a * rk x + R.bill v X f x)))
    (hE : ∀ y, E y = R.d Y y + ↑(n v * (a * rk y + R.bill v Y ((rep).mapScore f) y))) :
    (rep).Detects D E := by
  apply S.detects_of R
  · intro x
    rw [hD, hE, d_rep, S.bill_up R v hf, ← (S.map R.gen).scale, RankHom.rk_apply,
      mul_left_comm a, ← mul_add, mul_left_comm (n v), EReal.coe_mul,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (rep).scale_nonneg)
        (EReal.coe_ne_top _)]
  · intro e he y
    have hf' : (R.gen.iso e).rankHom.mapScore ((rep).mapScore f) = (rep).mapScore f :=
      Score.ext (funext fun t => he _)
    have hb := R.bill_iso v e ((rep).mapScore f) y
    rw [hf'] at hb
    change E ((R.gen.map e.hom).push y) = _
    have hr : rk ((R.gen.map e.hom).push y) = rk y :=
      ((R.gen.iso e).rankHom.rk_apply y).trans (one_mul _)
    rw [hE, hE y, R.d_iso, hb, hr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series

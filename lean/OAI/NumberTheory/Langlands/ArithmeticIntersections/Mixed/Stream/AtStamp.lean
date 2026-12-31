module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder

/-!
# Touch criteria from a ramp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem Stream.atStamp [LMS.RevalueAPI.{0}] {R : Arith} [Full R]
    [EvalRank] [HaveCanSpec] {p : Nat.Primes} {F : GField}
    {v : R.Place} {X : R.Bundle} (e : v.Eval) (hx : 0 < X.rank)
    {q : Target F X} {k : ℤ} {g : F.G} (hq : (q.ramp k g).Good)
    (s : Stream p v X) (y : AinfC p) {t} (ht : 0 ≤ t)
    (h : 0 < t → s.act e hx y t = (q.ramp k g).pt e hx t) :
    rk (s.display e hx y t) = t * q.mass ∧
    (∀ a ∈ Set.Ioc (0:ℝ) 1, (q.schedule e hx).strip k g a (a*t) ≤ s.display e hx y t) := by
  change X.rank * rk (s.act e hx y t) = _ ∧
    (∀ a ∈ Set.Ioc (0:ℝ) 1, e.pt (v.canSpec.strip 0 (a*t) X (q.level k g a)) ≤ s.act e hx y t)
  rcases ht.eq_or_lt with hh|hh
  · subst t
    rw [act, s.at_zero, e.pt_zero, LMS.rk_zero, mul_zero, zero_mul]
    refine ⟨rfl, fun a _ => ?_⟩
    rw [mul_zero, ← e.pt_zero]
    exact e.pt_mono ((v.canSpec.strip_upper 0 0 X _).trans (v.scalarLat_zero _).le)
  · rw [h hh, hq.rank e hx ht, mul_div_cancel₀ _ hx.ne']
    exact ⟨rfl,(hq.pt_le_iff e hx ht).mp le_rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

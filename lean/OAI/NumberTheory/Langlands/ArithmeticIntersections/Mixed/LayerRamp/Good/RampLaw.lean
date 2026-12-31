module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SendsEval
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Evaluated ramp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace LayerRamp.Good

open Arith Set
variable {R : Arith} [Full R] [HaveCanSpec] [LMS.RevalueAPI.{0}] [EvalRank]
  {X : R.Bundle} {u : LayerRamp X} (hu : u.Good) {v : R.Place}
  (e : v.Eval) (hx : 0 < X.rank) {t : ℝ}
include hu

theorem sends_eval (ht : 0 ≤ t) :
    (v.canSpec.prismEval e (X.row hx)).Sends (u.score.scale t) ⟨u.pt e hx t⟩ :=
  v.canSpec.sends_eval e (hu.sends v ht)

theorem rank (ht : 0 ≤ t) : rk (u.pt e hx t) = t * u.mass / X.rank := by
  have : RankCC (e.system (X.row hx)) := BTMetric.rankCC _
  have hz : rk (0 : e.Total (X.row hx)) = 0 := by
    change X.rank * rk (0 : e.system (X.row hx)) = 0
    simp
  have h := (hu.sends_eval e hx ht).rk_sub
  rw [Score.mean_scale _ ht, hu.mean, hz, sub_zero] at h
  exact (eq_div_iff hx.ne').mpr ((mul_comm ..).trans h)

theorem value (hx : 0 < X.rank) (ht : 0 ≤ t) : e.value (u.lat v t) = t * u.mass := by
  have h := hu.rank e hx ht
  rw [pt, e.rank_pt] at h
  change _ / X.rank = _ at h
  exact (div_left_inj' hx.ne').mp h

theorem pt_le_iff (ht : 0 ≤ t) {z} : u.pt e hx t ≤ z ↔
    ∀ s ∈ Ioc (0:ℝ) 1, e.pt (v.canSpec.strip 0 (s*t) X (u.level s)) ≤ z := by
  have h := hu.steps ht (hu.sends_eval e hx ht)
  have he (s) (hs : s ∈ Ioc (0:ℝ) 1) :
      ((v.canSpec.prismEval e (X.row hx)).strip 0 (s*t) (u.level s)).val =
      e.pt (v.canSpec.strip 0 (s*t) X (u.level s)) :=
    v.canSpec.strip_prismEval e _ (mul_nonneg hs.1.le ht) _
  constructor
  · intro hz s hs
    rw [← he _ hs]
    apply le_trans _ hz
    exact h.1 ⟨s,hs,rfl⟩
  · intro hz
    change (⟨_⟩ : e.Total (X.row hx)) ≤ ⟨z⟩
    apply h.2
    rintro _ ⟨s,hs,rfl⟩
    exact (he s hs).le.trans (hz s hs)

end LayerRamp.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

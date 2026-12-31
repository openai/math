module

public import OAI.NumberTheory.Langlands.ED.Mix.Elevates
public import OAI.NumberTheory.Langlands.ED.Mix.Forecast
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Subtracting out the denominator -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections

theorem Elevates.usc {R : Arith} {S : Type} [TopologicalSpace S]
    {X : S → Patch R} {V : S → R.Bundle}
    {L H : ∀ z, (V z).Cut} {d : S → ℝ} {b : ℝ}
    (k : ∀ z, Elevates (X z) (V z) (L z) (H z) b (d z)) (hd : Continuous d)
    (h : UpperSemicontinuous (fun z => (V z).d (H z))) :
    UpperSemicontinuous (fun z => (X z).d) := by
  have e z : (X z).d = (V z).d (H z) + ↑(-d z) := by
    rw [(k z).degree, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  simp_rw [e]
  exact h.add' (EReal.continuous_coe_iff.mpr hd.neg).upperSemicontinuous
    (fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

namespace Forecast

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {X : TimeGroup G → Patch R} {Y : Patch R} {g : Profile G}
  {m P : ℝ} {V : TimeGroup G → R.Bundle} {W : R.Bundle}
  {L H : ∀ z, (V z).Cut} {I O : W.Cut}
  {b : ℝ} {d : TimeGroup G → ℝ}
  (pt : ∀ z, Elevates (X z) (V z) (L z) (H z) b (d z))
  (hd : Continuous d)
  (sl : Elevates Y W I O (m * g.mass * b) (b * P + m * income g d))

include pt hd sl

theorem Exact.elevated (est : Exact g m P (fun z => ⟨V z,H z⟩) ⟨W,O⟩) : Exact g m P X Y := by
  intro u f hu hf rate rank
  have rate' z hz : Patch.Full ⟨V z,H z⟩ (u+b) (f z + d z) :=
    ⟨(pt z).rank.trans (by rw [(rate z hz).rank]), (pt z).degree.trans_le
      (by rw [EReal.coe_add]; exact add_le_add_left (rate z hz).top _)⟩
  apply (EReal.addLECancellable_coe (b * P + m * income g d)).add_le_add_iff_right.mp
  rw [← sl.degree]
  refine (est (f := fun z => f z + d z) (add_nonneg hu (pt 1).nonneg)
    (hf.add hd) rate' (sl.rank.trans (by rw [rank, mul_add]))).trans_eq ?_
  rw [income_add _ hf hd, ← EReal.coe_add]
  exact congrArg _ (by ring)

theorem Cost.elevated {k : TimeGroup G → ℝ} {p : ℝ}
    (est : ∀ {h : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ h → Continuous f →
      (∀ z ∈ tsupport g, IntervalBudget (V z) (L z) (H z) (k z) h (f z)) →
      R.rank O.obj ≤ m * g.mass * h ∧
      W.d O ≤ ↑(h * P + m * income g f + p * (m * g.mass * h - R.rank O.obj))) :
    Cost g m P k p X Y := by
  intro u f hu hf rate
  obtain ⟨r,e⟩ := est (f := fun z => f z + d z) (add_nonneg hu (pt 1).nonneg) (hf.add hd)
    (fun z hz => (pt z).budget (rate z hz))
  rw [sl.rank, mul_add] at r
  refine ⟨le_of_add_le_add_right r, ?_⟩
  apply (EReal.addLECancellable_coe (b * P + m * income g d)).add_le_add_iff_right.mp
  rw [← sl.degree]
  refine e.trans_eq ?_
  rw [sl.rank, income_add _ hf hd, ← EReal.coe_add]
  exact congrArg _ (by ring)

end Forecast
end OAI.NumberTheory.Langlands.ED.Mix

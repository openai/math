module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-!
# Depth traces of tensor idempotents

For a tensor-idempotent object the trace rises with slope one
until it is done. In particular tensor of such objects corresponds
to the pointwise minimum operation.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} [SlopeTensor R] {v : R.Place} (e : v.Eval)
  {X Y : R.C} (i : IsoA X (X ⊗ₒ X))

include i

public theorem slope_of_idempotent (t : ℝ) : e.slope X t = 0 ∨ e.slope X t = 1 := by
  have h := e.slope_iso i t
  rw [e.slope_tensor] at h
  by_cases h₀ : e.slope X t = 0
  · exact .inl h₀
  · right
    exact mul_left_cancel₀ h₀ (h.symm.trans (mul_one _).symm)

private theorem slope_le (t : ℝ) : e.slope X t ≤ 1 :=
  (e.slope_of_idempotent i t).elim (fun h => h.le.trans zero_le_one) Eq.le

public theorem trace_le_of_idempotent (t : ℝ) : e.trace X t ≤ max t 0 := by
  rcases le_total t 0 with ht|ht
  · rw [e.trace_of_nonpos X ht]
    exact le_max_right ..
  · calc
      _ ≤ e.slope X 0 * t := (e.trace_bounds X ht).2
      _ ≤ t := mul_le_of_le_one_left ht (e.slope_le i _)
      _ ≤ _ := le_max_left ..

private theorem full {t s} (hs : 0 ≤ s) (ht : s < e.trace X t) :
    e.slope X s = 1 ∧ s ≤ e.trace X s := by
  rcases e.slope_of_idempotent i s with h|h
  · have hle := (e.trace_le_loss X t).trans ((e.done_iff X s).mpr h)
    have hh := e.trace_le_of_idempotent i s
    rw [max_eq_left hs] at hh
    exact False.elim (ht.not_ge
      (((ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg X s)).mp hle).trans hh))
  · exact ⟨h, by simpa [h] using (e.trace_bounds X hs).1⟩

public theorem trace_eq_min_of_idempotent {s} (h : e.Done X s) (t : ℝ) :
    e.trace X t = min (max t 0) (e.trace X s) := by
  refine le_antisymm (le_min (e.trace_le_of_idempotent i _)
    ((ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg X s)).mp
      ((e.trace_le_loss X t).trans h))) ?_
  by_contra! hlt
  obtain ⟨r,h₁,h₂⟩ := exists_between hlt
  have hr := (e.trace_nonneg X t).trans h₁.le
  have ht : r < t := (lt_max_iff.mp (lt_min_iff.mp h₂).1).resolve_right hr.not_gt
  exact h₁.not_ge (((e.full i hr (lt_min_iff.mp h₂).2).2).trans
    (e.trace_mono X ht.le))

private theorem upper (Y : R.C) (t : ℝ) : e.trace (X ⊗ₒ Y) t ≤ e.trace Y t :=
  (e.trace_le_slope_mul ..).trans
    (mul_le_of_le_one_left (e.trace_nonneg ..) (e.slope_le i _))

public theorem trace_tensor_idempotent (j : IsoA Y (Y ⊗ₒ Y)) (t : ℝ) :
    e.trace (X ⊗ₒ Y) t = min (e.trace X t) (e.trace Y t) := by
  apply le_antisymm
  · exact le_min ((e.trace_iso (tBraid X Y) t).le.trans (e.upper j ..)) (e.upper i ..)
  by_contra! hlt
  obtain ⟨r,h₁,h₂⟩ := exists_between hlt
  obtain ⟨hx,hy⟩ := lt_min_iff.mp h₂
  have hr := (e.trace_nonneg _ t).trans h₁.le
  have ht : r < t := (lt_max_iff.mp
    (hx.trans_le (e.trace_le_of_idempotent i _))).resolve_right hr.not_gt
  have low := e.slope_mul_trace_le X Y r
  rw [(e.full i hr hx).1, one_mul] at low
  exact h₁.not_ge ((e.full j hr hy).2.trans
    (low.trans (e.trace_mono _ ht.le)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Cheap

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Cheap
open Sheet NFlag Arr
open scoped BigOperators

variable {W : Coh} [W.Metric] [W.TensorCompat] [W.Strict] [BackAPI] [Coh.BackLocal]
variable {R : Type} [Fintype R] {Z : Sector W R} {v : W.Place} {T err : ℝ}
  {E A B : W.C.Ob} {X f f' j : W.G.Back.NFlag}
  {s : R → W.G.Back.Arr}

section
variable (h : Cheap Z v T err E X A s f)
include h

theorem compare_add {y : R → W.G.Back.NFlag} (hy : ∀ r, W.StepF (A * E) (y r))
    (tj : W.TestF A j)
    (fix : ∀ r, (s r).act (j.rr (W.H E)) = j.rr (W.H E))
    {δ : ℝ} (near : ∀ r, (f.rr (W.H E) + (s r).act (j * X)).d₁ (y r) ≤ δ) :
    Z.priceF v T (A * E) y ≤ err + δ + W.deltaF T (A * E) y := by
  have a := tj.rr h.sep.neutral
  refine (h.pane.priceF_compare hy (fun r => a.toStepF.add (h.step r))).trans
    (add_le_add (add_le_add ?_ ?_) le_rfl)
  · refine (h.pane.priceF_add (fun _ => a.toStepF) h.step).trans ?_
    rw [h.pane.priceF_free a.toFreeF, zero_add]
    exact h.low
  · have := h.even.nonempty
    apply Finset.expect_le Finset.univ_nonempty
    intro r _
    have eq : j.rr (W.H E) + f * X = f.rr (W.H E) + j * X := by
      rwₒ [← h.sep_step.host, rr_add_mul, rr_add_mul, NFlag.add_comm]
    have := hy r
    rwₒ [d₁_comm, ← fix r, ← (h.iso r).push.add, eq, (h.iso r).push.add, h.fixed]
    exact near r

end

theorem cancel (h : Cheap Z v T err E X (A * B) s f')
    (a : W.Register A) (b : W.Register B)
    {y : R → W.G.Back.NFlag} (hy : ∀ r, W.StepF (B * E) (y r))
    (tf : W.TestF A f) (tj : W.TestF A j)
    (fix : ∀ r, (s r).act ((j.rr (W.H B)).rr (W.H E)) = (j.rr (W.H B)).rr (W.H E))
    {δ ε : ℝ} (df : f'.d₁ (f.rr (W.H B)) ≤ δ)
    (near : ∀ r, ((s r).act (j.rr (W.H B) * X)).d₁ (j * y r) ≤ ε) :
    Z.priceF v T (B * E) y ≤ err + (δ + ε) + 2 * W.deltaF T (B * E) y := by
  have be := b.mul h.sep
  have fj := tf.add tj
  refine ((h.panel be).priceF_cancel hy a fj.toStepF).trans ?_
  rw [two_mul, ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc]
  refine (h.compare_add (fun r => by rw [mul_assoc]; exact fj.toStepF.mul (hy r))
    (tj.rr b.neutral) fix (δ := δ + ε) ?_).trans (add_le_add le_rfl ?_)
  · intro r
    have := hy r
    rwₒ [← rr_add_mul]
    refine (d₁_add (by wt) (by wt) (by wt)).trans (add_le_add ?_ (near r))
    have rk : 0 < (W.H E).rk := by rw [W.rk_H]; exact h.sep.pos
    have e : f.rr (y r).host = (f.rr (W.H B)).rr (W.H E) := by
      rw [rr_eq, rr_eq, rr_eq, mul_assoc, anchor_mul_anchor, add_zero, this.host, W.H_mul]
    rwₒ [e, (push_rr_one (W.H (A*B)) rk).d₁]
    exact df
  · rw [mul_assoc]
    unfold Coh.deltaF
    exact Finset.expect_le_expect (fun r _ => fj.feeF_mul (hy r) a be h.tpos)

end OAI.NumberTheory.BSD.RADCOM.C14.Cheap

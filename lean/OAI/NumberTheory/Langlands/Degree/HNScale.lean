module

public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.Data.EReal.Inv

/-!
# Transporting slopes along a scaling isomorphism

If an order isomorphism scales rank and degree by a common positive
factor, it transports the slope filtration. The law of the slope
filtration scales by the same factor.
-/

public section

namespace OAI.NumberTheory.Langlands.Degree
open MeasureTheory

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
variable (D : Degree L) (E : Degree M) (e : L ≃o M)

private theorem scale_le {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a ≤ c * b ↔ a ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
      using this
  · intro h
    exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)

variable {c : ℝ} (hc : 0 < c)
  (hr : ∀ x, rk (e x) = c * rk x)
  (hd : ∀ x, E (e x) = c * D x)

include hc hr hd

omit [CutOK L] [CutOK M] in
theorem scale_net (t : ℝ) (x : L) : E.net t (e x) = c * D.net t x := by
  rw [net, net, hd, hr, mul_left_comm t, EReal.coe_mul,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le) (EReal.coe_ne_top _)]

theorem scale_opt (t : ℝ) (x : L) : E.IsOpt t (e x) ↔ D.IsOpt t x := by
  rw [isOpt_iff_forall_le, isOpt_iff_forall_le, e.surjective.forall]
  simp only [D.scale_net E e hc hr hd, scale_le hc]

theorem scale_hn_ge (t : ℝ) : E.hn.ge t = e (D.hn.ge t) := by
  have h₁ := (D.scale_opt E e hc hr hd t _).mpr (D.opt_hn_ge t)
  apply le_antisymm _ h₁.le_hn_ge
  obtain ⟨x,hx⟩ := e.surjective (E.hn.ge t)
  rw [← hx, e.le_iff_le]
  have h₂ := (D.scale_opt E e hc hr hd t x).mp (hx.symm ▸ E.opt_hn_ge t)
  exact h₂.le_hn_ge

theorem scale_hn_law : E.hn.law = c.toNNReal • D.hn.law := by
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [D.scale_hn_ge E e hc hr hd, hr, measureReal_nnreal_smul_apply, Score.law_real_Ici,
    Real.coe_toNNReal _ hc.le]
end OAI.NumberTheory.Langlands.Degree

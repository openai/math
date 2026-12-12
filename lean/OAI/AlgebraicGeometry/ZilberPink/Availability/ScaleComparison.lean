module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CostClasses
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Infinitesimal

/-! Cost bookkeeping across scales. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open Nonstandard
variable [M : World] [Arith M]

variable {u v w x y : ★ℝ}

lemma BoundLE.mist {p q : ★ℝ → Prop} (h : BoundLE p q) :
    BoundLE (Mist q) (Mist p) :=
  fun _ _ a _ b c => a b (h b c)

lemma BoundLE.drop (h : Huge u) {r : ℝ} (n : r < 0) :
    BoundLE (Cost u r) (Mist (Subpower u)) := by
  intro x hx c y hy d
  have z := (c.mul d.cost hx h).tiny (by simpa) (mul_nonneg hx hy) h
  exact lt_of_le_of_lt (le_abs_self _) z.abs_lt_one

lemma Mist.lt_neg (h : Mist (Subpower u) x) (hu : Huge u) :
    ∃ q : ℚ, q < 0 ∧ x < u ^ (q : ★ℝ) := by
  rcases le_or_gt x 0 with hx|hx
  · exact ⟨-1, by norm_num, hx.trans_lt (RealAPI.rpow_pos_of_pos hu.pos _)⟩
  have n : ¬ Subpower u x⁻¹ := by
    intro c
    have := h (inv_nonneg.mpr hx.le) c
    rwa [mul_inv_cancel₀ hx.ne',lt_self_iff_false] at this
  unfold Subpower Cost at n
  push Not at n
  obtain ⟨q,k,e⟩ := n
  refine ⟨-q,neg_neg_of_pos (by exact_mod_cast k),?_⟩
  rwa [Rat.cast_neg,RealAPI.rpow_neg hu.nonneg,
    lt_inv_comm₀ hx (RealAPI.rpow_pos_of_pos hu.pos _)]

/-- Two infinite scales widely separated. -/
structure Gap (u v : ★ℝ) : Prop where
  lower : Huge u
  upper : Huge v
  jump : Subpower v u

namespace Gap

lemma lift (h : Gap u v) : BoundLE (Poly u) (Subpower v) :=
  fun _ _ c => c.trans_subpower h.jump h.lower.nonneg h.upper

lemma poly (h : Gap u v) : BoundLE (Poly u) (Poly v) :=
  h.lift.trans .poly

lemma subpower (h : Gap u v) : BoundLE (Subpower u) (Subpower v) :=
  BoundLE.poly.trans h.lift

lemma trans (h : Gap u v) (g : Gap v w) : Gap u w :=
  ⟨h.lower,g.upper,g.subpower h.lower.nonneg h.jump⟩

lemma drop (h : Gap u v) {r} (n : r < 0) : BoundLE (Cost v r) (Mist (Poly u)) :=
  (BoundLE.drop h.upper n).trans h.lift.mist

lemma inv (h : Gap u v) : Mist (Poly u) v⁻¹ :=
  fun _ b c => (inv_mul_lt_iff₀ h.upper.pos).mpr
    (by simpa using (h.lift b c).lt h.upper)

open RealAPI

lemma exp (h : Huge u) : Gap u (sExp u) :=
  ⟨h,h.exp,by rw [subpower_iff_log h.exp h.one_le, log_exp]; exact h.log_div_tiny⟩

lemma exp_of_tiny (h : Huge u) (g : Huge v) (c : Tiny (u/v)) :
    Gap (sExp u) (sExp v) :=
  ⟨h.exp,g.exp,by rwa [subpower_iff_log g.exp h.exp.one_le,log_exp,log_exp]⟩

lemma exp_rpow (h : Huge u) (hx : Limited x) (px : 0 < st x) :
    Gap u (sExp (u^x)) := by
  have hx' := exp (h.rpow_of_st px)
  refine ⟨h,hx'.upper,?_⟩
  rw [subpower_iff_log hx'.upper h.one_le, log_exp,
    div_eq_mul_inv, ← rpow_neg h.nonneg]
  exact (h.subpower_log.cost.mul (hx.neg.cost_rpow h) h.log.nonneg h).tiny
    (by simpa) (mul_nonneg h.log.nonneg (rpow_nonneg h.nonneg _)) h

lemma rpow_pair (h : Huge u) (hx : Limited x) (hy : Limited y) (px : 0 < st x)
    (lt : st x < st y) :
    Gap (sExp (u^x)) (sExp (u^y)) := by
  apply exp_of_tiny (h.rpow_of_st px) (h.rpow_of_st (px.trans lt))
  rw [← rpow_sub h.pos]
  exact ((hx.sub hy).cost_rpow h).tiny (by rwa [hx.st_sub hy,sub_neg])
    (rpow_nonneg h.nonneg _) h

lemma rpow_end (h : Huge u) (hx : Limited x) (px : 0 < st x) (lt : st x < 1) :
    Gap (sExp (u^x)) (sExp u) := by
  simpa only [rpow_one] using rpow_pair h hx Limited.one px (by simpa)

end Gap
end OAI.AlgebraicGeometry.ZilberPink.Availability

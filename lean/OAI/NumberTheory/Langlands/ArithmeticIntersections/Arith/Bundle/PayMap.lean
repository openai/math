module

public import OAI.NumberTheory.Langlands.Degree.Course
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits

/-!
# Integral arrows respect lower optimizers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] {A B C : R.Bundle}

variable {f : Mor A.gen B.gen}

theorem Integral.gain_exchange (h : A.Integral B f) (t : ℝ)
    {x y} (hx : A.degree.Paid x) (hy : B.degree.Paid y) :
    B.degree.Paid (f.push x ⊔ y) ∧ A.degree.Paid (x ⊓ f.pull y) ∧
      A.degree.gain t x + B.degree.gain t y ≤
        B.degree.gain t (f.push x ⊔ y) + A.degree.gain t (x ⊓ f.pull y) := by
  have hd : A.degree x + B.degree y ≤
      B.degree (f.push x ⊔ y) + A.degree (x ⊓ f.pull y) := h.exchange x y
  obtain ⟨hu,hv⟩ := EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot
    (EReal.add_ne_bot_iff.mpr ⟨hx,hy⟩) hd)
  refine ⟨hu, hv, ?_⟩
  have hr : rk (f.push x ⊔ y) + rk (x ⊓ f.pull y) = rk x + rk y := R.rank_exchange f x y
  rw [← A.degree.coe_of_ne_bot hx, ← B.degree.coe_of_ne_bot hy,
    ← B.degree.coe_of_ne_bot hu, ← A.degree.coe_of_ne_bot hv,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
  unfold Degree.gain
  linarith only [hd, congrArg (t * ·) hr]

theorem Integral.course (h : A.Integral B f) {x y} (hxy : f.push x ≤ y) (t : ℝ) :
    f.push (A.degree.course x t) ≤ B.degree.course y t := by
  obtain ⟨hu,hv,hg⟩ := h.gain_exchange t (A.degree.course_paid x t) (B.degree.course_paid y t)
  rw [A.degree.gain_course, B.degree.gain_course] at hg
  rw [Mor.push_le_iff]
  refine (A.degree.course_le_cap t hv
    (inf_le_left.trans (A.degree.course_le _ _)) ?_).trans inf_le_right
  linarith only [hg, B.degree.gain_le_capacity t hu
    (sup_le ((f.push_mono (A.degree.course_le _ _)).trans hxy) (B.degree.course_le _ _))]

/-- Integral surjections of intervals do not increase downside. -/
theorem Integral.downside_le (h : A.Integral B f)
    {x x' y y'} (hl : f.push x ≤ y) (he : f.push x' ⊔ y = y')
    (hxx : x ≤ x') (hx : A.degree.Paid x') (hy : B.degree.Paid y') (t : ℝ) :
    B.degree.downside y y' t ≤ A.degree.downside x x' t := by
  apply B.degree.downside_le hy (le_sup_right.trans_eq he)
  intro z hz hyz hzy
  obtain ⟨_,hv,hg⟩ := h.gain_exchange t hx hz
  have e : f.push x' ⊔ z = y' :=
    le_antisymm (sup_le (le_sup_left.trans_eq he) hzy)
      (he.ge.trans (sup_le_sup le_rfl hyz))
  rw [e] at hg
  have lo := A.degree.le_downside t hv
    (le_inf hxx (Mor.push_le_iff.mp (hl.trans hyz))) inf_le_left
  linarith only [lo,hg]

theorem Fits.course {e : IsoA A.gen B.gen} (h : A.Fits B e)
    (x : A.Cut) (t : ℝ) :
    e.hom.push (A.degree.course x t) = B.degree.course (e.hom.push x) t := by
  have hx : e.inv.push (e.hom.push x) ≤ x := by
    rw [← Mor.seq_push, e.hom_inv, Mor.aid_push]
  apply le_antisymm (h.hom.course le_rfl _)
  have hi := e.hom.push_mono (h.inv.course hx t)
  rwa [← Mor.seq_push, e.inv_hom, Mor.aid_push] at hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

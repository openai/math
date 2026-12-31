module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Debit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Rectangular debit increments

Rectangles are tight against clear-grid passive events. More
generally if `b` is an active rectangle, `t` a passive event
and `y` lies between `b⊓t` and `t`, then adding `b` to `y`
has the expected cost. This drives the finite reading induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [R.Coherent] {X Y : R.Bundle}
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω Y.Cut}
    {x : X.Cut} {s t : Set Ω}

private lemma rectangle :
    (X.reader Y G).rect x s = Sb.tensor x (G.cut s) :=
  (Sb.tensor_eq_inf ..).symm

namespace ClearGrid

variable (hc : Y.ClearGrid G)
include hc

lemma rational_cut (hs : UpperEvent s) : Y.Rational (G.cut s) :=
  d_ne_bot.mp (by rw [show Y.d (G.cut s) = 0 from hc s hs]; simp)

lemma rational_rect (hx : X.Rational x) (hs : UpperEvent s) :
    (X.tensor Y).Rational ((X.reader Y G).rect x s) := by
  rw [rectangle]
  exact hx.tensor (hc.rational_cut hs)

lemma debit_rect (hx : X.Rational x) (hs : UpperEvent s) :
    (X.tensor Y).debit ((X.reader Y G).rect x s) = X.debit x * G.law.real s := by
  have h := d_tensor hx (hc.rational_cut hs)
  rw [← rectangle, (hc.rational_rect hx hs).debit_d, hx.debit_d,
    show Y.d (G.cut s) = 0 from hc s hs, zero_mul, add_zero, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff, neg_mul, neg_inj] at h
  rw [← G.rk_cut hs]
  exact h

lemma rational_right (X : R.Bundle) (hs : UpperEvent s) :
    (X.tensor Y).Rational ((X.reader Y G).right s) := by
  simpa using hc.rational_rect X.rational_top hs

lemma rational_left (hx : X.Rational x) :
    (X.tensor Y).Rational ((X.reader Y G).left x) := by
  simpa using hc.rational_rect hx .univ

lemma debit_cross (hx : X.Rational x) (ht : UpperEvent t) :
    (X.tensor Y).debit ((X.reader Y G).left x ⊔ (X.reader Y G).right t) +
      (X.tensor Y).debit ((X.reader Y G).rect x t) =
      (X.tensor Y).debit ((X.reader Y G).left x) + (X.tensor Y).debit ((X.reader Y G).right t) := by
  have h := d_cross hx (hc.rational_cut ht)
  have hl : (X.reader Y G).left x = Sb.tensor x ⊤ := (Sb.tensor_top ..).symm
  have hr : (X.reader Y G).right t = Sb.tensor ⊤ (G.cut t) := (Sb.top_tensor ..).symm
  have hL := hc.rational_left hx
  have hR := hc.rational_right X ht
  rwa [← hl, ← hr, ← rectangle, hL.debit_d, hR.debit_d, (hc.rational_rect hx ht).debit_d,
    (hL.sup hR).debit_d, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    ← neg_add, ← neg_add, neg_inj] at h

lemma debit_insert (hx : X.Rational x) (hs : UpperEvent s) (ht : UpperEvent t)
    {y} (hy : (X.tensor Y).Rational y) (hyt : y ≤ (X.reader Y G).right t)
    (hm : (X.reader Y G).rect x (s ∩ t) ≤ y) :
    (X.tensor Y).debit ((X.reader Y G).rect x s ⊔ y) =
      (X.tensor Y).debit y +
        X.debit x * (G.law.real s - G.law.real (s ∩ t)) := by
  let r := X.reader Y G
  have hb := hc.rational_rect hx hs
  have hinter : r.rect x s ⊓ r.right t = r.rect x (s ∩ t) := by
    rw [RectReader.rect, RectReader.rect, inf_assoc, r.right_inter hs ht]
  rw [← hinter] at hm
  apply le_antisymm
  · have he : r.rect x s ⊓ y = r.rect x (s ∩ t) := by
      rw [← hinter]
      exact le_antisymm (inf_le_inf le_rfl hyt) (le_inf inf_le_left hm)
    have h := hb.debit_uncross hy
    rw [he,hc.debit_rect hx hs,hc.debit_rect hx (hs.inter ht)] at h
    linarith only [h]
  have hR := hc.rational_right X ht
  have h₁ := (hb.sup hy).debit_uncross hR
  have he : (r.rect x s ⊔ y) ⊓ r.right t = y := by
    rw [sup_comm, sup_inf_assoc_of_le _ hyt, sup_eq_left.mpr hm]
  rw [he, sup_assoc, sup_eq_right.mpr hyt] at h₁
  have hl : r.rect x s ≤ r.left x := inf_le_left
  have hm' : (r.rect x s ⊔ r.right t) ⊓ r.left x = r.rect x (s ∪ t) := by
    rw [sup_inf_assoc_of_le _ hl, r.rect_union x hs ht, inf_comm]
    rfl
  have hj : (r.rect x s ⊔ r.right t) ⊔ r.left x = r.left x ⊔ r.right t := by
    rw [sup_comm, ← sup_assoc, sup_eq_left.mpr hl]
  have h₂ := (hb.sup hR).debit_uncross (hc.rational_left hx)
  rw [hm',hj,hc.debit_rect hx (hs.union ht)] at h₂
  have h₃ := hc.debit_cross hx ht
  rw [hc.debit_rect hx ht] at h₃
  have h₄ := MeasureTheory.measureReal_union_add_inter (μ := G.law) (s := s) ht.meas
  linarith only [h₁,h₂,h₃,congrArg (X.debit x * ·) h₄]

end ClearGrid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

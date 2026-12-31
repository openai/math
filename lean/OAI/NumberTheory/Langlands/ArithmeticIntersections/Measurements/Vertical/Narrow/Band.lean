module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Desk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
Band extension calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L} {a b a' b' r : ℝ}

lemma Band.mono (h : Band P B K J a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Band P B K J a' b' :=
  { h with bounds hd k :=
      ⟨(add_le_add (le_refl _) (EReal.coe_le_coe_iff.mpr ha)).trans (h.bounds hd k).1,
       (h.bounds hd k).2.trans (add_le_add (le_refl _) (EReal.coe_le_coe_iff.mpr hb))⟩ }

lemma Band.refl (hk : K.Good) : Band P B K K 0 0 where
  source := hk
  target := hk
  sub := .refl _
  append := .refl
  bounds hd _ := by rw [hd.after_eq]; simp

lemma Band.trans (h : Band P B K J a b) (k : Band P B J H a' b') :
    Band P B K H (a+a') (b+b') where
  source := h.source
  target := k.target
  sub := h.sub.trans k.sub
  append := h.append.trans k.append k.sub k.source k.target
  bounds hd q := by
    obtain ⟨l,u⟩ := h.bounds hd (q.right k.sub)
    have e := k.bounds
      (hd.after h.sub h.target h.append (q.right k.sub))
      (q.left h.sub).after
    rw [Desk.after_after,k.sub.union_left] at e
    rw [EReal.coe_add,EReal.coe_add,← add_assoc,← add_assoc]
    exact ⟨(add_le_add l le_rfl).trans e.1,e.2.trans (add_le_add u le_rfl)⟩

lemma Band.union (h : Band P B K J a b) (s : K.Sub H) (hh : H.Good)
    (k : K.Apart H J) :
    Band P B H (H.union J) a b where
  source := hh
  target := hh.union h.target (k.compat s h.sub)
  sub := Kit.sub_union_left
  append := h.append.union s hh h.target (k.compat s h.sub)
  bounds {d} hd q := by
    have q' : d.Open K J := (d.image_apart k).trans (q.right (k.compat s h.sub).sub_union_right)
    rw [hd.after_union]
    exact h.bounds (hd.mono s) q'

lemma Band.rename (h : Band P B K J a b) (he : Pins B e) :
    Band P B (K.rename e) (J.rename e) a b where
  source := h.source.rename _
  target := h.target.rename _
  sub := h.sub.rename _
  append := h.append.rename h.target _
  bounds hd q := by
    have k := h.bounds (hd.before he) (Desk.open_before.mpr q)
    rw [Desk.before_after] at k
    exact k

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

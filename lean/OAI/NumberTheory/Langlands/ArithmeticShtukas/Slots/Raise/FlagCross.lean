module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag
import Mathlib.Tactic.Linarith

/-!
# Crossing flags

Strength invariant at crossing parameter ≥ slope. Also sharper delay
after crossing (for raised cut-cross).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X : B.N}

local notation "Δ" => B.W.Delay

namespace Flag
variable {T : ℝ → B.N} {a b l c d q : ℝ} {F L : Flag T}
variable {x : B.W.Mat X (T a)}

def Cross (F L : Flag T) (q : ℝ) : Prop :=
  ∀ ⦃a b l⦄, 0 < l → l ≤ b → b ≤ a →
    Δ (F.C a b ≫ₐ L.C b l - L.C a l) (q*(b-l))

lemma Cross.tail (h : F.Cross L q) (hq : 0 ≤ q) (hl : 0 < l)
    (hb : 0 < b) (ha : b ≤ a) : Δ (F.tail a b ≫ₐ L.C a l) (q*(b-l)) := by
  rcases le_total b l with e|e
  · exact Wires.delay_nonpos (mul_nonpos_of_nonneg_of_nonpos hq (by linarith))
  have z := dL (h hl e ha) (F.tail a b)
  rw [Mor.seq_sub, ← Mor.seq_assoc, F.off hb ha, Mor.zero_seq] at z
  replace z := dSub dNil z
  rwa [sub_sub_cancel] at z

lemma tail_strong (F : Flag T) (hc : 0 ≤ c) (ha : b ≤ a) :
    F.Strong c (F.tail a b) (c*b) := by
  intro l hl hla
  rcases le_total l b with e|e
  · rw [F.mute hl e ha]
    exact dNil
  · exact Wires.delay_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left e hc))

variable [B.Central]

lemma Strong.change_flag (h : F.Strong c x d) (hc : 0 < c) (e : F.Cross L c) :
    L.Strong c x d := by
  intro l hl ha
  rw [sub_eq_add_neg]
  refine h.test hc (hl.trans_le ha) _ (Wires.delay_nonpos ?_) ?_
  · linarith [mul_nonneg hc.le hl.le]
  intro j hj hja
  exact (e.tail hc.le hl hj hja).mono (by linarith)

lemma Controls.change_flag {G : Gauge (T a)} (h : F.Controls c G)
    (e : F.Cross L c) (e' : L.Cross F c) :
    L.Controls c G where
  pos := h.pos
  size := h.size
  high := h.high.change_flag h.pos e
  lo _ ha := h.iff.mpr ((L.tail_strong h.pos.le ha).change_flag h.pos e')

private lemma cut_price (h : F.Strong c x d) (hc : 0 < c) (hq : c ≤ q)
    (e : F.Cross L q) (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    Δ (x ≫ₐ (F.C a b ≫ₐ L.C b l - L.C a l)) (d + ((q-c)*b - q*l)) := by
  have hb0 := hl.trans_le hb
  have eq := e hl hb ha
  refine h.test hc (hb0.trans_le ha) _ (eq.mono (by linarith [mul_pos hc hb0])) ?_
  intro j hj hja
  rcases le_total j b with l|l
  · exact (dL eq _).mono (by linarith [mul_le_mul_of_nonneg_left l hc.le])
  rw [Mor.seq_sub, ← Mor.seq_assoc, F.mute hb0 l hja, Mor.zero_seq]
  refine dSub dNil ((e.tail (hc.le.trans hq) hl hj hja).mono ?_)
  linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hq)]

lemma delay_cross {G : Gauge (T a)} {H : Gauge (T l)}
    (h : F.Controls c G) (k : L.Controls c H)
    (hq : c ≤ q) (e : F.Cross L q) (hb : l ≤ b) (ha : b ≤ a)
    {f} (r : Raised G H 0 (F.C a b ≫ₐ L.C b l - L.C a l) f) :
    Δ f ((q-c)*(b-l)) := by
  rw [r.delay, sub_zero, ← Mor.seq_assoc, k.iff]
  intro j hj hjl
  rw [Mor.seq_assoc, Mor.sub_seq, Mor.seq_assoc,
    L.trans hj hjl hb, L.trans hj hjl (hb.trans ha)]
  refine (cut_price h.high h.pos hq e hj (hjl.trans hb) ha).mono ?_
  linarith [mul_le_mul_of_nonneg_left hjl (sub_nonneg.mpr hq)]

/-- Bridge between two slopes on the same flag. -/
lemma Controls.bridge {G H : Gauge (T a)} (h : F.Controls c G) (k : F.Controls q H)
    {s} (hs : max (c-q) 0 * a ≤ s) :
    Raised G H s (aid _) (rise G H s (aid _)) := by
  apply rise_ok
  rw [Mor.aid_seq, k.iff]
  intro l hl hla
  refine (h.high hl hla).mono ?_
  have t := mul_le_mul (le_max_left (c-q) 0) hla hl.le (le_max_right ..)
  linarith

end Flag

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag
import Mathlib.Tactic.Linarith

/-!
# Raising flag arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}

local notation "Δ" => B.W.Delay

namespace Flag.Controls
variable [B.Central]
variable {T S : ℝ → B.N} {a b s c q : ℝ} {F : Flag T} {L : Flag S}
variable {G : Gauge (T a)}

lemma cut {H : Gauge (T b)} (h : F.Controls c G) (k : F.Controls c H) (ha : b ≤ a) :
    Raised G H 0 (F.C a b) (rise G H 0 (F.C a b)) := by
  apply rise_ok
  rw [← Mor.seq_assoc, k.iff, sub_zero]
  exact h.high.cut ha

lemma incl {H : Gauge (T b)} (h : F.Controls c G) (k : F.Controls c H) (ha : b ≤ a) :
    Raised H G 0 (F.I b a) (rise H G 0 (F.I b a)) := by
  apply rise_ok
  rw [← Mor.seq_assoc, h.iff, sub_zero]
  exact k.high.enter k.pos.le k.size ha

lemma jet {H : Gauge (S a)} (h : F.Controls c G) (k : L.Controls c H)
    (f : ∀ a, B.W.Mat (T a) (S a))
    (e : ∀ l, 0 < l → l ≤ a → F.C a l ≫ₐ f l = f a ≫ₐ L.C a l) :
    Raised G H 0 (f a) (rise G H 0 (f a)) := by
  apply rise_ok
  rw [← Mor.seq_assoc, k.iff, sub_zero]
  intro l hl ha
  rw [Mor.seq_assoc, ← e l hl ha, ← Mor.seq_assoc]
  exact dR (h.high hl ha) _

lemma error {H : Gauge (S b)} (h : F.Controls c G) (k : L.Controls c H)
    (hq : c ≤ q) {f f' : B.W.Mat (T a) (S b)} (r : Raised G H s f f')
    (cross : ∀ l, 0 < l → l ≤ b → Δ (f ≫ₐ L.C b l) (q*(a-l))) :
    Δ f' ((q-c)*(a-b) + s) := by
  rw [r.delay, ← Mor.seq_assoc, k.iff]
  intro l hl hb
  rw [Mor.seq_assoc]
  refine ((h.high.all h.size).seq (cross l hl hb)).mono ?_
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)]

lemma cross_error {H : Gauge (S b)} (h : F.Controls c G) (k : L.Controls c H)
    (hq : c ≤ q) (ha : b ≤ a)
    (f : ∀ l, B.W.Mat (T l) (S l)) (f₀ : B.W.Mat (T a) (S a))
    (e : ∀ l, 0 < l → l ≤ b → F.C b l ≫ₐ f l = f b ≫ₐ L.C b l)
    (cross : ∀ l, 0 < l → l ≤ a →
      Δ (F.C a l ≫ₐ f l - f₀ ≫ₐ L.C a l) (q*(a-l)))
    {z} (r : Raised G H s (F.C a b ≫ₐ f b - f₀ ≫ₐ L.C a b) z) :
    Δ z ((q-c)*(a-b) + s) := by
  apply h.error k hq r
  intro l hl hb
  rw [Mor.sub_seq, Mor.seq_assoc, ← e l hl hb, ← Mor.seq_assoc,
    F.trans hl hb ha, Mor.seq_assoc, L.trans hl hb ha]
  exact cross l hl (hb.trans ha)

end Flag.Controls

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

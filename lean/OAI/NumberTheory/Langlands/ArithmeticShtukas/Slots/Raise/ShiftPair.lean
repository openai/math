module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag
import Mathlib.Tactic.Linarith

/-!
# Shift pairs

Both prior insertion (paired with identity) and origin radix (paired
with restriction) are exact on prefixes up to size shift `s`.
They raise with price `-c*s`, keeping same kernel as their partner.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y : B.N}

local notation "Δ" => B.W.Delay
local notation "K" => B.W.coeff

namespace Flag
variable {T : ℝ → B.N} (F : Flag T) {a b c : ℝ}

/-- Shift by price prior s. Kernel law as delay equivalence. -/
structure Pair (s : ℝ) (f : B.W.Mat X (T a)) (y : B.W.Mat X (T b)) : Prop where
  pos : 0 < s
  eqn : a-b=s
  land : f ≫ₐ F.C a s = 0
  prefix_iff {l t : ℝ} (hl : 0 < l) (hb : l ≤ b) (e : s=t-l)
    {Y : B.N} (x : B.W.Mat Y X) (d : ℝ) :
    Δ (x ≫ₐ f ≫ₐ F.C a t) d ↔ Δ (x ≫ₐ y ≫ₐ F.C b l) d

variable {F} {s : ℝ} {f f' : B.W.Mat X (T a)} {y y' : B.W.Mat X (T b)}

lemma Pair.strong (p : F.Pair s f y) (hb : 0 < b) (x : B.W.Mat Y X) (d : ℝ) :
    F.Strong c (x ≫ₐ f) (d + c*s) ↔ F.Strong c (x ≫ₐ y) d := by
  have e := p.eqn
  constructor
  · intro h l hl hbl
    rw [Mor.seq_assoc, ← p.prefix_iff hl hbl (t := l+s) (by linarith),
      ← Mor.seq_assoc]
    exact (h (add_pos hl p.pos) (by linarith)).mono (by linarith)
  · intro h t ht ha
    rw [Mor.seq_assoc]
    rcases le_or_gt t s with l|l
    · rw [← F.trans ht l (by linarith), ← Mor.seq_assoc f, p.land, Mor.zero_seq,
        Mor.seq_zero]
      exact dNil
    · have hl : t-s ≤ b := by linarith
      rw [p.prefix_iff (sub_pos.mpr l) hl (by linarith), ← Mor.seq_assoc]
      exact (h (sub_pos.mpr l) hl).mono (by linarith)

variable [B.Central] {G : Gauge X} {H : Gauge (T a)} {J : Gauge (T b)}

lemma Pair.integral (p : F.Pair s f y)
    (h : F.Controls c H) (k : F.Controls c J) (r : Raised G J 0 y y') :
    Raised G H (-(c*s)) f (rise G H (-(c*s)) f) := by
  apply rise_ok
  have e := (r.delay 0).mp (Wires.delay_nonpos le_rfl)
  rw [← Mor.seq_assoc, k.iff, sub_zero, zero_add] at e
  rwa [← Mor.seq_assoc, h.iff, sub_neg_eq_add, p.strong k.size]

lemma Pair.ker (p : F.Pair s f y)
    (h : F.Controls c H) (k : F.Controls c J)
    (r : Raised G H (-(c*s)) f f') (r' : Raised G J 0 y y') (d : ℝ) :
    (K f' d).ker = (K y' d).ker := by
  apply ker_test_eq
  intro x
  rw [r.delay_after, r'.delay_after, sub_neg_eq_add, sub_zero]
  simp only [← Mor.seq_assoc, h.iff, k.iff, p.strong k.size]

end Flag

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

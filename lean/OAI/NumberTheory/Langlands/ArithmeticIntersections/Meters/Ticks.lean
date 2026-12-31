module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DialWeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Divides

/-!
# Ticks: exact grid slot proportions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Drawer _root_.Filter Selection

/-- Rational proportion to base time 1. -/
def Tick (t : PosReal) := ∃ k l : ℕ, (k+1:ℝ) * t.val = (l+1:ℝ)

namespace DialWeight

lemma count_add {a b c : PosReal} (h : a.val + b.val = c.val) :
    ∀ᶠ n in atTop, count a n + count b n = count c n := by
  filter_upwards [(Slice.plus a b c h).eventually_OK] with n hn
  have he : Slot a n ⊕ Slot b n ≃ Slot c n := Slot.concat _ hn
  simp only [count, ← Nat.card_congr he, Nat.card_sum, Nat.cast_add]

lemma count_many (a : PosReal) (k : ℕ) :
    ∀ᶠ n in atTop, count (many a k) n = (k+1:ℝ) * count a n := by
  induction k with
  | zero => simp [many]
  | succ k ih =>
    have h : a.val + (many a k).val = (many a (k+1)).val := rfl
    filter_upwards [ih,count_add h] with n hn he
    rw [← he,hn,Nat.cast_succ]; ring

lemma tick {a : PosReal} (h : Tick a) :
    ∀ᶠ n in atTop, count a n = a.val * count 1 n := by
  obtain ⟨k,l,he⟩ := h
  have hm : many a k = many 1 l := Subtype.ext (by
    rw [many_val,many_val,he,show (1:PosReal).val = 1 from rfl,mul_one])
  filter_upwards [count_many a k, count_many 1 l] with n h₁ h₂
  apply mul_left_cancel₀ (show (k+1:ℝ) ≠ 0 by positivity)
  rw [← h₁,hm,h₂,← he,mul_assoc]

end DialWeight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

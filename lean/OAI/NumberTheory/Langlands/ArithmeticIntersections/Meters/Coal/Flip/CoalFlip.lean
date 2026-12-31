module

public import Mathlib.Data.ZMod.Basic

/-!
# A bounded-carry involution
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

namespace Flip

variable {a b : ℕ} [NeZero b]

/- The pivot operation: add s (first symbol) to t (second), mod b.
Then holding the result k fixed, replace s by k-s mod a.
Finally adjust t to keep pivot k. -/

def reflect (h : b ≤ a) (k : ZMod b) (s : Fin a) : Fin a :=
  ⟨if s.val ≤ k.val then k.val - s.val else a + k.val - s.val,
    by have := k.val_lt; split <;> omega⟩

lemma turn (h : b ≤ a) (k : ZMod b) (s : Fin a) :
    reflect h k (reflect h k s) = s := by
  ext
  simp only [reflect]
  split_ifs <;> omega

abbrev Slot (a b : ℕ) := Fin a × ZMod b

def pivot (x : Slot a b) : ZMod b := x.2 + x.1.val

variable (h : b ≤ a)

def flip (x : Slot a b) : Slot a b :=
  let k := pivot x
  let i := reflect h k x.1
  (i,k-i.val)

lemma invol : Function.Involutive (flip h) := by
  intro x
  have e : pivot (flip h x) = pivot x := sub_add_cancel ..
  rw [flip,e]
  simp only [flip,turn]
  exact Prod.ext rfl (add_sub_cancel_right ..)

abbrev Fuse (a b : ℕ) := Bool × Fin (a/b+1)

def carry (x : Slot a b) : Fuse a b :=
  (decide (x.1.val ≤ (pivot x).val),
   ⟨(flip h x).1.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right (flip h x).1.isLt.le)⟩)

lemma lower (x : Slot a b) :
    ((flip h x).1.val : ZMod b) = x.2 + if (carry h x).1 then 0 else a := by
  simp only [flip, reflect, carry,decide_eq_true_eq]
  split
  · rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,pivot,add_sub_cancel_right,Nat.cast_zero,add_zero]
  · rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,pivot,
      ← add_assoc,add_sub_cancel_right,add_comm]

lemma recover {x y : Slot a b} (e : x.2 = y.2) (j : carry h x = carry h y) :
    (flip h x).1 = (flip h y).1 := by
  ext
  have lo : ((flip h x).1.val : ZMod b) = ((flip h y).1.val : ZMod b) := by
    rw [lower,lower,e,j]
  have r := congrArg ZMod.val lo
  rw [ZMod.val_natCast,ZMod.val_natCast] at r
  have q : (flip h x).1.val / b = (flip h y).1.val / b :=
    congrArg (fun z => z.2.val) j
  exact (Nat.mod_add_div ..).symm.trans (by rw [r,q,Nat.mod_add_div])

end Flip
end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packed lanes

Elementary lemmas for doing many small operations at once with the kernel's
natural-number arithmetic. A lane is just a digit in base `2 ^ w`.

As usual, actual computations should only use modest bit widths.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Pack

open Finset

def base (w : ℕ) := 1 <<< w
def mask (w : ℕ) := base w - 1

/-- Digit `i` (least significant = 0). -/
def lane (w i x : ℕ) := (x >>> (w * i)) &&& mask w

/-- Broadcast to `n` digits. -/
def rep (w n x : ℕ) := x * (mask (w * n) / mask w)

/-- Sum of digits times place values. -/
noncomputable def pack (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base w ^ i

variable {w i n x y : ℕ}

theorem base_eq (w : ℕ) : base w = 2 ^ w := by
  rw [base, Nat.shiftLeft_eq, one_mul]

theorem base_pos (w : ℕ) : 0 < base w := (base_eq w).symm ▸ Nat.two_pow_pos w

theorem base_mul (w n : ℕ) : base (w * n) = base w ^ n := by
  rw [base_eq, pow_mul, base_eq]

theorem and_mask (w x : ℕ) : x &&& mask w = x % base w := by
  rw [mask, base_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem shiftLeft (w i x : ℕ) : x <<< (w * i) = x * base w ^ i := by
  rw [Nat.shiftLeft_eq, ← base_mul, base_eq]

theorem shiftRight (w i x : ℕ) : x >>> (w * i) = x / base w ^ i := by
  rw [Nat.shiftRight_eq_div_pow, ← base_mul, base_eq]

theorem lane_div_mod (w i x : ℕ) : lane w i x = x / base w ^ i % base w := by
  rw [lane, and_mask, shiftRight]

theorem lane_mod_div (w i x : ℕ) : lane w i x = x % (base w ^ (i + 1)) / base w ^ i := by
  rw [lane_div_mod, pow_succ, Nat.mod_mul_right_div_self]

theorem lane_lt (w i x : ℕ) : lane w i x < base w := by
  rw [lane_div_mod]
  exact Nat.mod_lt _ (base_pos _)

theorem lane_zero (w i : ℕ) : lane w i 0 = 0 := by simp [lane_div_mod]

theorem lane_low (w x : ℕ) : lane w 0 x = x % base w := by
  rw [lane_div_mod, pow_zero, Nat.div_one]

theorem lane_of_lt (h : x < base w ^ n) (hi : n ≤ i) : lane w i x = 0 := by
  have le : base w ^ n ≤ base w ^ i := Nat.pow_le_pow_right (base_pos _) hi
  rw [lane_div_mod, Nat.div_eq_of_lt (h.trans_le le), Nat.zero_mod]

theorem lane_congr (h : x ≡ y [MOD base w ^ n]) (hi : i < n) :
    lane w i x = lane w i y := by
  have e : x % base w ^ (i + 1) = y % base w ^ (i + 1) :=
    h.of_dvd (pow_dvd_pow _ hi)
  rw [lane_mod_div, lane_mod_div, e]

/-! ## Packing -/

variable {f g : ℕ → ℕ}

theorem pack_succ (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n + 1) f = pack w n f + f n * base w ^ n :=
  sum_range_succ _ _

theorem pack_congr (h : ∀ i < n, f i = g i) : pack w n f = pack w n g :=
  sum_congr rfl fun i hi => congrArg (· * _) (h i (mem_range.mp hi))

theorem pack_mono (h : ∀ i < n, f i ≤ g i) : pack w n f ≤ pack w n g :=
  sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n (fun i => f i + g i) = pack w n f + pack w n g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (w n x : ℕ) (f : ℕ → ℕ) :
    pack w n (fun i => x * f i) = x * pack w n f := by
  simp only [pack, mul_sum, mul_assoc]

theorem pack_lane (w n x : ℕ) :
    pack w n (fun i => lane w i x) = x % base w ^ n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack_succ, ih, pow_succ, lane_div_mod, mul_comm, ← Nat.mod_mul]

theorem pack_lane_modEq (w n x : ℕ) :
    pack w n (fun i => lane w i x) ≡ x [MOD base w ^ n] := by
  rw [pack_lane]; exact Nat.mod_mod _ _

theorem pack_lt (h : ∀ i < n, f i < base w) : pack w n f < base w ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pow_succ']
    have a := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    calc
      _ < base w ^ n + f n * base w ^ n := Nat.add_lt_add_right a _
      _ = (f n + 1) * base w ^ n := by rw [add_mul, one_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (h n (Nat.lt_succ_self n))

theorem lane_pack (h : ∀ j < n, f j < base w) (hi : i < n) :
    lane w i (pack w n f) = f i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have small (j : ℕ) (hj : j < n) := h j (Nat.lt_succ_of_lt hj)
    rw [pack_succ]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | il
    · rw [lane_div_mod, Nat.add_mul_div_right _ _ (Nat.pow_pos (base_pos _)),
        Nat.div_eq_of_lt (pack_lt small), zero_add, Nat.mod_eq_of_lt (h _ hi)]
    · exact (lane_congr (Nat.add_mul_mod_self_right ..) il).trans (ih small il)

theorem lane_pack_modEq (small : ∀ j < n, f j < base w)
    (h : x ≡ pack w n f [MOD base w ^ n]) (hi : i < n) :
    lane w i x = f i :=
  (lane_congr h hi).trans (lane_pack small hi)

theorem modEq_iff : x ≡ y [MOD base w ^ n] ↔ ∀ i < n, lane w i x = lane w i y := by
  refine ⟨fun e _ h => lane_congr e h, fun h => ?_⟩
  rw [Nat.ModEq, ← pack_lane, ← pack_lane]
  exact pack_congr h

theorem one_lt_base (hw : 0 < w) : 1 < base w := by
  rw [base_eq]
  exact (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self

theorem le_of_lane_le (hw : 0 < w) (h : ∀ i, lane w i x ≤ lane w i y) : x ≤ y := calc
  _ = pack w x (fun i => lane w i x) :=
    ((pack_lane ..).trans (Nat.mod_eq_of_lt (Nat.lt_pow_self (one_lt_base hw)))).symm
  _ ≤ pack w x (fun i => lane w i y) := pack_mono (fun i _ => h i)
  _ ≤ y := by rw [pack_lane]; exact Nat.mod_le _ _

theorem eq_of_lane_eq (hw : 0 < w) (h : ∀ i, lane w i x = lane w i y) : x = y :=
  Nat.le_antisymm (le_of_lane_le hw fun i => (h i).le)
    (le_of_lane_le hw fun i => (h i).ge)

/-! ## Arithmetic without carries -/

theorem lane_add (h : ∀ j ≤ i, lane w j x + lane w j y < base w) :
    lane w i (x + y) = lane w i x + lane w i y := by
  refine lane_pack_modEq (f := fun j => lane w j x + lane w j y)
    (fun j hj => h j (Nat.le_of_lt_succ hj)) ?_ (Nat.lt_succ_self i)
  rw [pack_add]
  exact (pack_lane_modEq ..).symm.add (pack_lane_modEq ..).symm

theorem lane_mul (h : ∀ j ≤ i, x * lane w j y < base w) :
    lane w i (x * y) = x * lane w i y := by
  refine lane_pack_modEq (f := fun j => x * lane w j y)
    (fun j hj => h j (Nat.le_of_lt_succ hj)) ?_ (Nat.lt_succ_self i)
  rw [pack_mul]
  exact (pack_lane_modEq ..).symm.mul_left x

theorem lane_sub (le : y ≤ x) (h : ∀ j ≤ i, lane w j y ≤ lane w j x) :
    lane w i (x - y) = lane w i x - lane w i y := by
  refine lane_pack_modEq (f := fun j => lane w j x - lane w j y)
    (fun j _ => (Nat.sub_le ..).trans_lt (lane_lt ..)) ?_ (Nat.lt_succ_self i)
  apply Nat.ModEq.add_right_cancel (pack_lane_modEq w _ y).symm
  rw [Nat.sub_add_cancel le, ← pack_add,
    pack_congr (fun j hj => Nat.sub_add_cancel (h j (Nat.le_of_lt_succ hj)))]
  exact (pack_lane_modEq ..).symm

/-! ## Broadcasts -/

theorem rep_eq (hw : 0 < w) (n x : ℕ) : rep w n x = pack w n (fun _ => x) := by
  rw [rep, pack, ← mul_sum, Nat.geomSum_eq (one_lt_base hw), mask, base_mul]
  rfl

theorem lane_rep (hw : 0 < w) (h : x < base w) (hi : i < n) :
    lane w i (rep w n x) = x := by
  rw [rep_eq hw]
  exact lane_pack (fun _ _ => h) hi

theorem rep_lt (hw : 0 < w) (h : x < base w) : rep w n x < base w ^ n := by
  rw [rep_eq hw]
  exact pack_lt (fun _ _ => h)

/-! ## Bitwise operations -/

theorem lane_and (w i x y : ℕ) : lane w i (x &&& y) = lane w i x &&& lane w i y := by
  simp only [lane, and_mask, base_eq, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem lane_or (w i x y : ℕ) : lane w i (x ||| y) = lane w i x ||| lane w i y := by
  simp only [lane, and_mask, base_eq, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem lane_xor (w i x y : ℕ) : lane w i (x ^^^ y) = lane w i x ^^^ lane w i y := by
  simp only [lane, and_mask, base_eq, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem lane_shiftRight (w i x n : ℕ) :
    lane w i (x >>> (w * n)) = lane w (n + i) x := by
  rw [shiftRight, lane_div_mod, lane_div_mod, pow_add, Nat.div_div_eq_div_mul]

theorem lane_shiftLeft_of_lt (w x : ℕ) (h : i < n) :
    lane w i (x <<< (w * n)) = 0 := by
  rw [shiftLeft, lane_mod_div, Nat.mod_eq_zero_of_dvd, Nat.zero_div]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) x

theorem lane_shiftLeft (w x n i : ℕ) :
    lane w (n + i) (x <<< (w * n)) = lane w i x := by
  rw [← lane_shiftRight, shiftLeft, shiftRight,
    Nat.mul_div_cancel _ (Nat.pow_pos (base_pos _))]

/-- Intra-lane logical shift right: shift the whole number and
clear the top bits of each lane. (For logical shift left it
suffices to clear would-be overflow bits first, then use `lane_mul`.) -/
theorem lane_shiftRight_mask (i x : ℕ) {s : ℕ} (h : s ≤ w) :
    lane w i (x >>> s) &&& mask (w - s) = lane w i x >>> s := by
  rw [lane, and_mask, and_mask, lane, and_mask, ← Nat.shiftRight_add, add_comm s,
    Nat.shiftRight_add]
  let y := x >>> (w * i)
  change (y >>> s) % base w % base (w - s) = (y % base w) >>> s
  have e : base w = 2 ^ s * base (w - s) := by
    rw [base_eq, base_eq, ← pow_add, Nat.add_sub_cancel' h]
  rw [e, Nat.mod_mul_left_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_mul_right_div_self]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Pack

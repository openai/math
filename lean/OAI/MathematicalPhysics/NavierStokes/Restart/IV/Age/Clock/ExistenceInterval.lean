module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

/-!
# Epoch times

With scale ratio `n`, tick `t` in the child's timeline corresponds to
`dn n t` in its parent's timeline, independently of the physical clock
modulations. Iterate to get a slot time from a younger epoch's unit time.
Only ordered-field lemmas here; for specialization to the slot base
(at reals, Hyper and Col) see `StableCascade.CommonClock`.

See Paper II "Units and notation" and `A17:clocks`; IV §F.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace Restart.IV.Age.Clock

open Set

variable {K : Type*} [Field K] (n : K)

/-- Child tick time to parent. -/
def dn (t : K) := 1 + t / n ^ 2
/-- Parent tick time to child. -/
def up (t : K) := (t - 1) * n ^ 2

/-- Send from younger site through `a` parent jumps. -/
def dnN (a : ℕ) := (dn n)^[a]
/-- Send through `a` child jumps. -/
def upN (a : ℕ) := (up n)^[a]

/-- Slot tick at epoch boundary (slot reaches age `a`). -/
def start (a : ℕ) := dnN n a 0
/-- Ideal infinite endpoint. -/
def last := n ^ 2 / (n ^ 2 - 1)
/-- Time conversion multiplier through `a` child jumps. -/
def factor (a : ℕ) := (n ^ 2) ^ a

lemma dn_zero : dn n 0 = 1 := by simp [dn]
lemma up_one : up n 1 = 0 := by simp [up]

lemma dnN_zero (t : K) : dnN n 0 t = t := rfl
lemma dnN_one (t : K) : dnN n 1 t = dn n t := rfl
lemma dnN_add (a b : ℕ) (t : K) : dnN n (a + b) t = dnN n a (dnN n b t) :=
  Function.iterate_add_apply ..
lemma dnN_succ (a : ℕ) (t : K) : dnN n (a + 1) t = dn n (dnN n a t) :=
  Function.iterate_succ_apply' ..
lemma dnN_succ' (a : ℕ) (t : K) : dnN n (a + 1) t = dnN n a (dn n t) := rfl

lemma upN_zero (t : K) : upN n 0 t = t := rfl
lemma upN_one (t : K) : upN n 1 t = up n t := rfl
lemma upN_add (a b : ℕ) (t : K) : upN n (a + b) t = upN n a (upN n b t) :=
  Function.iterate_add_apply ..
lemma upN_succ (a : ℕ) (t : K) : upN n (a + 1) t = up n (upN n a t) :=
  Function.iterate_succ_apply' ..
lemma upN_succ' (a : ℕ) (t : K) : upN n (a + 1) t = upN n a (up n t) := rfl

lemma start_zero : start n 0 = 0 := rfl
lemma start_one : start n 1 = 1 := dn_zero n

lemma start_add (a b : ℕ) : start n (a + b) = dnN n a (start n b) :=
  dnN_add ..

lemma start_succ (a : ℕ) : start n (a + 1) = dn n (start n a) :=
  dnN_succ ..

lemma start_succ' (a : ℕ) : start n (a + 1) = dnN n a 1 := by
  rw [start_add, start_one]

lemma factor_zero : factor n 0 = 1 := pow_zero _
lemma factor_succ (a : ℕ) : factor n (a + 1) = factor n a * n ^ 2 := pow_succ ..

lemma dnN_eq (a : ℕ) (t : K) : dnN n a t = start n a + (factor n a)⁻¹ * t := by
  induction a with
  | zero => rw [dnN_zero, start_zero, factor_zero, inv_one, one_mul, zero_add]
  | succ a ih =>
    rw [dnN_succ, ih, start_succ, factor_succ, mul_inv_rev]
    unfold dn
    ring

variable [LinearOrder K]

/-- Half-open timeline up to (not including) `last`; in general an
ordered-field time in `life` need not fall within any actual finite epoch. -/
def life := Ico 0 (last n)
/-- Single-epoch window at age `a`. -/
def window (a : ℕ) := Ico (start n a) (start n (a + 1))

lemma window_zero : window n 0 = Ico 0 1 := by
  rw [window, start_zero, start_one]

/-- Hypothesis in the clock API. -/
def Good := 2 ≤ n

namespace Good
variable {n} [IsStrictOrderedRing K] (h : Good n)
include h

omit [IsStrictOrderedRing K] in
lemma two_le : 2 ≤ n := h
lemma pos : 0 < n := zero_lt_two.trans_le h.two_le
lemma sq_pos : 0 < n ^ 2 := pow_pos h.pos _
lemma factor_pos (a : ℕ) : 0 < factor n a := pow_pos h.sq_pos _

lemma dn_strict : StrictMono (dn n) :=
  fun _ _ e => add_lt_add_right (div_lt_div_of_pos_right e h.sq_pos) _

lemma up_strict : StrictMono (up n) :=
  fun _ _ e => mul_lt_mul_of_pos_right (sub_lt_sub_right e _) h.sq_pos

lemma dnN_strict (a : ℕ) : StrictMono (dnN n a) := h.dn_strict.iterate a

lemma upN_strict (a : ℕ) : StrictMono (upN n a) := h.up_strict.iterate a

lemma dn_up (t : K) : dn n (up n t) = t := by
  rw [dn, up, mul_div_cancel_right₀ _ h.sq_pos.ne', add_sub_cancel]

lemma up_dn (t : K) : up n (dn n t) = t := by
  rw [up, dn, add_sub_cancel_left, div_mul_cancel₀ _ h.sq_pos.ne']

lemma dnN_upN (a : ℕ) (t : K) : dnN n a (upN n a t) = t :=
  Function.LeftInverse.iterate h.dn_up a t

lemma upN_dnN (a : ℕ) (t : K) : upN n a (dnN n a t) = t :=
  Function.LeftInverse.iterate h.up_dn a t

lemma upN_eq (a : ℕ) (t : K) : upN n a t = factor n a * (t - start n a) := by
  apply (h.dnN_strict a).injective
  rw [h.dnN_upN, dnN_eq, inv_mul_cancel_left₀ (h.factor_pos a).ne', add_sub_cancel]

lemma one_lt : 1 < n := one_lt_two.trans_le h.two_le
lemma denom_pos : 0 < n ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ h.one_lt (by decide))

lemma last_sub_one : last n - 1 = 1 / (n ^ 2 - 1) := by
  rw [last, div_sub_one h.denom_pos.ne', sub_sub_cancel]

lemma one_lt_last : 1 < last n :=
  (one_lt_div h.denom_pos).mpr (sub_lt_self _ zero_lt_one)

lemma last_pos : 0 < last n := zero_lt_one.trans h.one_lt_last

lemma last_lt_two : last n < 2 := by
  rw [last, div_lt_iff₀ h.denom_pos]
  nlinarith [h.two_le]

lemma up_last : up n (last n) = last n := by
  rw [up, h.last_sub_one, one_div, mul_comm, last, div_eq_mul_inv]

lemma dn_last : dn n (last n) = last n := by
  simpa only [h.up_last] using h.dn_up (last n)

lemma dnN_last (a : ℕ) : dnN n a (last n) = last n :=
  Function.iterate_fixed h.dn_last a

lemma upN_last (a : ℕ) : upN n a (last n) = last n :=
  Function.iterate_fixed h.up_last a

lemma last_sub_dnN (a : ℕ) (t : K) :
    last n - dnN n a t = (last n - t) / factor n a := by
  nth_rw 1 [← h.dnN_last a]
  rw [dnN_eq, dnN_eq]
  ring

lemma last_sub_start (a : ℕ) : last n - start n a = last n / factor n a := by
  rw [start, h.last_sub_dnN, sub_zero]

lemma start_strict : StrictMono (start n) :=
  strictMono_nat_of_lt_succ fun a => by
    rw [start_succ']
    exact h.dnN_strict a zero_lt_one

lemma start_nonneg (a : ℕ) : 0 ≤ start n a :=
  h.start_strict.monotone (Nat.zero_le a)

lemma start_lt_last (a : ℕ) : start n a < last n :=
  (h.dnN_strict a h.last_pos).trans_eq (h.dnN_last a)

lemma dn_lifespan (t : K) : dn n t ∈ Ico 1 (last n) ↔ t ∈ life n := by
  nth_rw 1 [← dn_zero n, ← h.dn_last]
  rw [mem_Ico, h.dn_strict.le_iff_le, h.dn_strict.lt_iff_lt]
  rfl

lemma up_lifespan (t : K) : up n t ∈ life n ↔ t ∈ Ico 1 (last n) := by
  rw [← h.dn_lifespan, h.dn_up]

lemma dn_window (a : ℕ) (t : K) : dn n t ∈ window n (a + 1) ↔ t ∈ window n a := by
  rw [window, mem_Ico]
  nth_rw 1 [start_succ n (a + 1)]
  nth_rw 1 [start_succ n a]
  rw [h.dn_strict.le_iff_le, h.dn_strict.lt_iff_lt]
  rfl

lemma up_window (a : ℕ) (t : K) : up n t ∈ window n a ↔ t ∈ window n (a + 1) := by
  rw [← h.dn_window, h.dn_up]

lemma dnN_window (a : ℕ) (t : K) : dnN n a t ∈ window n a ↔ t ∈ Ico 0 1 := by
  rw [window, start_succ', start, mem_Ico, (h.dnN_strict a).le_iff_le,
    (h.dnN_strict a).lt_iff_lt, mem_Ico]

lemma upN_unit (a : ℕ) (t : K) : upN n a t ∈ Ico 0 1 ↔ t ∈ window n a := by
  rw [← h.dnN_window a, h.dnN_upN]

lemma window_lifespan (a : ℕ) : window n a ⊆ life n :=
  Ico_subset_Ico (h.start_nonneg a) (h.start_lt_last _).le

lemma unique {a b : ℕ} {t : K} (ha : t ∈ window n a) (hb : t ∈ window n b) : a = b := by
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp (h.start_strict.lt_iff_lt.mp (ha.1.trans_lt hb.2))
  · exact Nat.lt_succ_iff.mp (h.start_strict.lt_iff_lt.mp (hb.1.trans_lt ha.2))

lemma window_prefix {a b : ℕ} (hab : a < b) :
    window n a ⊆ Ico 0 (start n b) :=
  Ico_subset_Ico (h.start_nonneg a) (h.start_strict.monotone hab)

end Good

lemma exists_window {b : ℕ} {t : K} (ht : t ∈ Ico 0 (start n b)) :
    ∃ a : Fin b, t ∈ window n a := by
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico b (start n) ht)
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, h⟩

end Restart.IV.Age.Clock

end

end OAI.MathematicalPhysics.NavierStokes

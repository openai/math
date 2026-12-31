module

public import OAI.Combinatorics.Langlands.Crossing.State
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-!
# Normally ordered exterior fields

We define matrix entries for normally ordered fields (at 1) directly by recursion
and calculate their graded commutators with the single-mode deletion operators.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset

abbrev Mat := State → State → ℤ

def unitMat : Mat := fun a b => if a = b then 1 else 0

/-- Contribution of one mode in adding a letter to a normally ordered field.
Here `s` is the sign of the current field. -/
def pushMode (s f g : ℤ) (d : ℕ) (M : Mat) : Mat :=
  fun a b => f * dn d a * M (tog d a) b + s * g * dn d b * M a (tog d b)

def push (s : ℤ) (f g : ℕ → ℤ) : Mat →ₗ[ℤ] Mat where
  toFun M a b := ∑ d ∈ a ∪ b, pushMode s (f d) (g d) d M a b
  map_add' M N := by
    funext a b
    simp only [pushMode, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (by intros; ring)
  map_smul' c M := by
    funext a b
    simp only [pushMode, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (by intros; ring)

theorem push_expand (s : ℤ) (f g : ℕ → ℤ) (M : Mat) {a b : State} {t : Finset ℕ}
    (ha : a ⊆ t) (hb : b ⊆ t) :
    push s f g M a b = ∑ d ∈ t, pushMode s (f d) (g d) d M a b := by
  apply sum_subset (union_subset ha hb)
  intro d _ hd
  simp only [mem_union, not_or] at hd
  simp [pushMode, dn_zero hd.1, dn_zero hd.2]

/-- Graded commutator with deletion. -/
def act (s : ℤ) (d : ℕ) (M : Mat) : Mat :=
  fun a b => up d a * M (tog d a) b - s * dn d b * M a (tog d b)

theorem act_unit (d : ℕ) : act 1 d unitMat = 0 := by
  funext a b
  by_cases h : tog d a = b
  · subst b; simp [act, unitMat, dn_tog]
  · have h' : a ≠ tog d b := by rintro rfl; simp at h
    simp [act, unitMat, h, h']

theorem act_pushMode (s f g : ℤ) (d e : ℕ) (M : Mat) (a b : State) :
    act (-s) d (pushMode s f g e M) a b + pushMode (-s) f g e (act s d M) a b =
      if e = d then f * M a b else 0 := by
  calc
    _ = (if e = d then (1 : ℤ) else 0) * f * M (tog d (tog e a)) b := by
      simp only [act, pushMode]
      rw [tog_comm e d a, tog_comm e d b]
      linear_combination
        f * M (tog d (tog e a)) b * up_dn a d e +
        s^2 * g * M a (tog d (tog e b)) * dn_dn b d e
    _ = _ := by by_cases h : e = d <;> simp [h]

theorem act_push (s : ℤ) (f g : ℕ → ℤ) (d : ℕ) (M : Mat) :
    act (-s) d (push s f g M) = f d • M - push (-s) f g (act s d M) := by
  rw [eq_sub_iff_add_eq]
  funext a b
  let t := insert d (a ∪ b)
  have ht : d ∈ t := mem_insert_self ..
  have ha : a ⊆ t := (subset_union_left ..).trans (subset_insert ..)
  have hb : b ⊆ t := (subset_union_right ..).trans (subset_insert ..)
  have hh {x : State} (hx : x ⊆ t) : tog d x ⊆ t := by
    intro i hi
    by_cases h : i = d
    · rwa [h]
    · exact hx ((mem_tog_other h).mp hi)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [push_expand _ _ _ _ ha hb]
  unfold act
  rw [push_expand _ _ _ _ (hh ha) hb, push_expand _ _ _ _ ha (hh hb), mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact (sum_congr rfl (fun e _ => act_pushMode s (f e) (g e) d e M a b)).trans (by simp [ht])

/-- List labels; data `f`, `g` specify the coefficients in each mode
for creation and deletion respectively. -/
def Y (f g : ℕ → ℕ → ℤ) : List ℕ → Mat
  | [] => unitMat
  | p::x => push (alt x.length) (f p) (g p) (Y f g x)

abbrev Slot (x : List ℕ) := Fin x.length

def cut (x : List ℕ) (i : Slot x) : List ℕ := x.eraseIdx i.val

def val (x : List ℕ) (i : Slot x) : ℕ := x[i.val]

variable (p : ℕ) (x : List ℕ)

theorem cut_length (i : Slot x) : (cut x i).length + 1 = x.length := by
  have := i.isLt
  simp [cut, List.length_eraseIdx]
  omega

@[simp] theorem cut_zero : cut (p::x) (0 : Fin (x.length+1)) = x := rfl
@[simp] theorem cut_succ (i : Slot x) : cut (p::x) i.succ = p :: cut x i := rfl

@[simp] theorem val_zero : val (p::x) (0 : Fin (x.length+1)) = p := rfl
@[simp] theorem val_succ (i : Slot x) : val (p::x) i.succ = val x i := rfl

theorem sum_slot_cons {M : Type*} [AddCommMonoid M] (f : Slot (p::x) → M) :
    ∑ i, f i = f (0 : Fin (x.length+1)) + ∑ i : Slot x, f i.succ :=
  Fin.sum_univ_succ (n := x.length) f

instance : IsEmpty (Slot []) := Fin.isEmpty

variable (f g : ℕ → ℕ → ℤ)

/-- The graded commutator is a sum over omitted letters. -/
theorem act_Y (d : ℕ) :
    act (alt x.length) d (Y f g x) =
      ∑ i : Slot x, (alt i.val * f (val x i) d) • Y f g (cut x i) := by
  induction x with
  | nil => rw [sum_of_isEmpty, Y, List.length_nil, alt_zero, act_unit]
  | cons p x ih =>
    rw [Y, show alt (p::x).length = _ from alt_succ x.length, act_push, ih, map_sum, sum_slot_cons,
      cut_zero, val_zero, Fin.val_zero, alt_zero, one_mul,
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    have hs : -alt x.length = alt (cut x i).length := by
      rw [neg_eq_iff_eq_neg, ← alt_succ, cut_length]
    rw [hs, map_smul, val_succ, cut_succ, Y, Fin.val_succ, alt_succ, neg_mul, neg_smul]

theorem act_Y_apply (d : ℕ) (a b : State) :
    up d a * Y f g x (tog d a) b =
      alt x.length * dn d b * Y f g x a (tog d b) +
        ∑ i : Slot x, alt i.val * f (val x i) d * Y f g (cut x i) a b := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  change act _ _ _ _ _ = _
  rw [act_Y]
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Sign of reversal. -/
def rev : ℕ → ℤ
| 0 => 1
| n+1 => alt n * rev n

theorem rev_sq (n : ℕ) : rev n ^ 2 = 1 := by
  induction n with
  | zero => simp [rev]
  | succ n ih => rw [rev, mul_pow, alt_sq, ih, one_mul]

theorem rev_two (n : ℕ) : rev (n+2) = - rev n := by
  rw [rev, rev, alt_succ, neg_mul, ← mul_assoc, ← pow_two, alt_sq, one_mul]

/-- Swapping coefficients of creation and deletion transposes the field
up to the sign of reversal. -/
theorem swap_Y (a b : State) :
    Y g f x a b = rev x.length * Y f g x b a := by
  induction x generalizing a b with
  | nil =>
    simp only [Y, unitMat, List.length_nil, rev, one_mul, eq_comm (a := a)]
  | cons p x ih =>
    rw [Y, Y, List.length_cons, rev,
      push_expand _ _ _ _ subset_union_left subset_union_right,
      push_expand _ _ _ _ subset_union_right subset_union_left, mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    unfold pushMode
    rw [ih, ih]
    linear_combination
      -g p d * dn d a * rev x.length * Y f g x b (tog d a) * alt_sq x.length

end OAI.Combinatorics.Langlands.Crossing

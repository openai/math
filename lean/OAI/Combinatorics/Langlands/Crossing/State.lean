module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Exterior-algebra states
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset

abbrev State := Finset ℕ

def wt (a : State) : ℕ := ∑ d ∈ a, (2*d + 1)

@[simp] theorem wt_empty : wt ∅ = 0 := sum_empty

variable {a : State} {d : ℕ}

theorem wt_insert (hd : d ∉ a) : wt (insert d a) = 2*d + 1 + wt a :=
  sum_insert hd

theorem step_le_wt (hd : d ∈ a) : 2*d + 1 ≤ wt a :=
  single_le_sum (f := fun i => 2*i + 1) (by intros; omega) hd

def bath (n : ℕ) : Finset State := ((range n).powerset).filter (fun a => wt a ≤ n)

@[simp] theorem mem_bath {n} : a ∈ bath n ↔ wt a ≤ n := by
  simp only [bath, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h d hd
  have := step_le_wt hd
  exact mem_range.mpr (by omega)

def shell (m : ℤ) : Finset State := (bath m.toNat).filter (fun a => wt a = m)

@[simp] theorem mem_shell {m} : a ∈ shell m ↔ wt a = m := by
  simp only [shell, mem_filter, mem_bath]
  omega

/-- Alternating sign. -/
def alt (n : ℕ) : ℤ := (-1)^n

@[simp] theorem alt_zero : alt 0 = 1 := pow_zero _
@[simp] theorem alt_succ (n : ℕ) : alt (n+1) = -alt n := by simp [alt, pow_succ]

theorem alt_add (n m : ℕ) : alt (n+m) = alt n * alt m := pow_add _ _ _

theorem alt_sq (n : ℕ) : (alt n)^2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [alt_succ, neg_sq, ih]

open scoped symmDiff

/-- Toggle mode d. -/
def tog (d : ℕ) (a : State) : State := {d} ∆ a

@[simp] theorem tog_tog (d : ℕ) (a : State) : tog d (tog d a) = a := by
  simp [tog]

theorem tog_comm (d e : ℕ) (a : State) : tog d (tog e a) = tog e (tog d a) := by
  unfold tog; rw [← symmDiff_assoc, symmDiff_comm ({d} : State) {e}, symmDiff_assoc]

@[simp] theorem mem_tog : d ∈ tog d a ↔ d ∉ a := by
  simp [tog, Finset.mem_symmDiff]

theorem mem_tog_other {e} (h : d ≠ e) : d ∈ tog e a ↔ d ∈ a := by
  simp [tog, Finset.mem_symmDiff, h]

theorem tog_eq_insert (h : d ∉ a) : tog d a = insert d a := by
  ext e; rcases eq_or_ne e d with rfl|hne
  · simp [h]
  · simp [mem_tog_other hne, hne]

theorem wt_tog_up (h : d ∉ a) : wt (tog d a) = 2*d + 1 + wt a := by
  rw [tog_eq_insert h, wt_insert h]

theorem wt_tog_dn (h : d ∈ a) : wt a = 2*d + 1 + wt (tog d a) := by
  simpa using wt_tog_up (show d ∉ tog d a by simpa)

def sgn (d : ℕ) (a : State) : ℤ := alt #(a.filter (· < d))

theorem sgn_tog_le {e} (h : d ≤ e) : sgn d (tog e a) = sgn d a := by
  unfold sgn; congr 2
  ext i
  rcases eq_or_ne i e with rfl|hne
  · simp [not_lt.mpr h]
  · simp [mem_tog_other hne]

theorem sgn_tog_gt {e} (h : e < d) : sgn d (tog e a) = -sgn d a := by
  have aux (x : State) (he : e ∉ x) : sgn d (tog e x) = -sgn d x := by
    unfold sgn
    rw [tog_eq_insert he, filter_insert, ite_eq_left h, card_insert_of_notMem (by simp [he]), alt_succ]
  by_cases he : e ∈ a
  · simpa using (congrArg Neg.neg (aux (tog e a) (by simpa))).symm
  · exact aux a he

/-- Coefficient for removing a mode. -/
def dn (d : ℕ) (a : State) : ℤ := if d ∈ a then sgn d a else 0

/-- Coefficient for inserting a mode. -/
def up (d : ℕ) (a : State) : ℤ := if d ∈ a then 0 else sgn d a

theorem dn_zero (h : d ∉ a) : dn d a = 0 := ite_eq_right h

theorem up_zero (h : d ∈ a) : up d a = 0 := ite_eq_left h

theorem dn_tog : dn d (tog d a) = up d a := by simp [dn, up, sgn_tog_le]

theorem up_tog : up d (tog d a) = dn d a := by simp [dn, up, sgn_tog_le]

theorem up_dn (a : State) (d e : ℕ) :
    up d a * dn e (tog d a) + dn e a * up d (tog e a) = if e = d then 1 else 0 := by
  rcases eq_or_ne e d with rfl|ne
  · rw [dn_tog, up_tog, ite_eq_left rfl]; unfold dn up sgn
    split <;> simp [← pow_two, alt_sq]
  simp only [dn, up, mem_tog_other ne, mem_tog_other (Ne.symm ne), ite_eq_right ne]
  split
  · simp
  split
  · rcases lt_or_gt_of_ne ne with h|h
    · rw [sgn_tog_le h.le, sgn_tog_gt h]; ring
    · rw [sgn_tog_le h.le, sgn_tog_gt h]; ring
  · simp

theorem dn_dn (a : State) (d e : ℕ) :
    dn d a * dn e (tog d a) + dn e a * dn d (tog e a) = 0 := by
  rcases eq_or_ne e d with rfl|ne
  · rw [dn_tog]; unfold dn up; split <;> simp
  simp only [dn, mem_tog_other ne, mem_tog_other (Ne.symm ne)]
  split
  · split
    · rcases lt_or_gt_of_ne ne with h|h
      · rw [sgn_tog_le h.le, sgn_tog_gt h]; ring
      · rw [sgn_tog_le h.le, sgn_tog_gt h]; ring
    · simp
  · simp

end OAI.Combinatorics.Langlands.Crossing

module

public import OAI.Combinatorics.Langlands.Crossing.Expansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dual labels
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset

variable {m j : ℕ} {f g : List ℕ → ℤ}

theorem Hits.sub (hf : Hits m j f) (hg : Hits m j g) : Hits m j (f - g) := by
  intro D
  obtain ⟨X,hX⟩ := hf D
  obtain ⟨Y,hY⟩ := hg D
  refine ⟨X - Y, ?_⟩
  intro y hl hs a b S T hS hT
  simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  linear_combination hX y hl hs a b S T hS hT - hY y hl hs a b S T hS hT

theorem Hits.smul (hf : Hits m j f) (t : ℤ) : Hits m j (t • f) := by
  intro D
  obtain ⟨X,hX⟩ := hf D
  refine ⟨t • X, ?_⟩
  intro y hl hs a b S T hS hT
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ t, ← mul_sum]
  linear_combination t * hX y hl hs a b S T hS hT

/-- Span by vacuum rows with length m and sum at most j. -/
inductive Span (m j : ℕ) : (List ℕ → ℤ) → Prop where
  | row (x : List ℕ) : x.length = m → x.sum ≤ j → Span m j (vac x)
  | sub {f g : _} : Span m j f → Span m j g → Span m j (f - g)
  | smul {f : _} (t : ℤ) : Span m j f → Span m j (t • f)

theorem Span.hits (hm : 0 < m) (hf : Span m j f) : Hits m j f := by
  induction hf with
  | row x hl hs => exact hits_vac x m j hm hl hs
  | sub _ _ ih jh => exact ih.sub jh
  | smul t _ ih => exact ih.smul t

/-- We can adjoin a mode contracting against `(q+s).choose p`, by finite differences. -/
def adjoin (p s : ℕ) (f : List ℕ → ℤ) (y : List ℕ) : ℤ :=
  ∑ i : Slot y, alt i.val * (((s + val y i).choose p : ℤ) * f (cut y i))

theorem adjoin_vac (p : ℕ) (x : List ℕ) :
    adjoin p p (vac x) = (alt x.length * alt p) • vac (p::x) := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, vac, mul_sum, adjoin]
  refine sum_congr rfl (fun i _ => ?_)
  unfold cc
  calc
    _ = (alt x.length)^2 * (alt p)^2 * (alt i.val * (((p + val y i).choose p : ℤ) * vac x (cut y i))) :=
      by rw [alt_sq, alt_sq, mul_one, one_mul]
    _ = _ := by ring

theorem adjoin_rec (p s : ℕ) :
    adjoin (p+1) s f = adjoin (p+1) (s+1) f - adjoin p s f := by
  funext y
  simp only [adjoin, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [add_right_comm s 1, Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem Span.adjoin_diag (hf : Span m j f) (p : ℕ) (k : ℕ) (hk : p+j ≤ k) :
    Span (m+1) k (adjoin p p f) := by
  induction hf with
  | row x hl hs =>
    rw [adjoin_vac]
    exact smul _ (row _ (by simp [hl]) (by rw [List.sum_cons]; omega))
  | @sub f g _ _ ih jh =>
    convert sub ih jh using 1
    funext y; simp only [adjoin, Pi.sub_apply, mul_sub, sum_sub_distrib]
  | @smul f t _ ih =>
    convert smul t ih using 1
    funext y; simp only [adjoin, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, mul_sum]

theorem Span.extend (hf : Span m j f) (p s k : ℕ) (hs : s ≤ p) (hk : p+j ≤ k) :
    Span (m+1) k (adjoin p s f) := by
  induction p generalizing s with
  | zero => rw [Nat.eq_zero_of_le_zero hs]; exact hf.adjoin_diag 0 k hk
  | succ p ih =>
    induction hs using Nat.decreasingInduction with
    | self => exact hf.adjoin_diag _ _ hk
    | of_succ s hs jh =>
      rw [adjoin_rec]
      exact sub jh (ih s (by omega) (by omega))

def dual : List ℕ → List ℕ → ℤ
  | [] => vac []
  | p::x => adjoin p 0 (dual x)

theorem span_dual (x : List ℕ) : Span x.length x.sum (dual x) := by
  induction x with
  | nil => exact .row [] rfl le_rfl
  | cons p x ih =>
    rw [List.sum_cons, List.length_cons, dual]
    exact ih.extend p 0 _ (by omega) le_rfl

theorem val_mem (y : List ℕ) (i : Slot y) : val y i ∈ y :=
  List.getElem_mem i.isLt

theorem cut_sorted {y : List ℕ} (hy : y.Pairwise (· > ·)) (i : Slot y) :
    (cut y i).Pairwise (· > ·) :=
  hy.sublist (List.eraseIdx_sublist _ _)

theorem dual_eq (x y : List ℕ)
    (hx : x.Pairwise (· > ·)) (hy : y.Pairwise (· > ·))
    (hl : y.length = x.length) (hs : y.sum ≤ x.sum) :
    dual x y = if x = y then 1 else 0 := by
  induction x generalizing y with
  | nil =>
    have : y = [] := List.length_eq_zero_iff.mp hl
    simp [this, dual, vac]
  | cons p x ih =>
    cases y with
    | nil => simp at hl
    | cons q y =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      rw [dual, adjoin, sum_slot_cons]
      simp only [cut_zero, cut_succ, val_zero, val_succ, zero_add, Fin.val_zero, alt_zero, one_mul]
      rw [List.length_cons, List.length_cons] at hl
      rw [List.sum_cons, List.sum_cons] at hs
      rw [sum_eq_zero, add_zero]
      · by_cases hpq : p ≤ q
        · rw [ih y hx'.2 hy'.2 (by omega) (by omega)]
          by_cases h : x = y
          · subst y
            have : p = q := by omega
            simp [this]
          · simp [h]
        · simp [Nat.choose_eq_zero_of_lt (not_le.mp hpq), show p ≠ q by omega]
      · intro i _
        rcases le_or_gt p (val y i) with h|h
        · have gt := hy'.1 _ (val_mem y i)
          have ne : x ≠ q :: cut y i := by
            rintro rfl
            have := hx'.1 q List.mem_cons_self
            omega
          have sort := cut_sorted hy i.succ
          rw [cut_succ] at sort
          rw [ih _ hx'.2 sort, ite_eq_right ne, mul_zero, mul_zero]
          · rw [List.length_cons]; have := cut_length y i; omega
          · rw [List.sum_cons]; have := cut_sum y i; omega
        · simp [Nat.choose_eq_zero_of_lt h]

end OAI.Combinatorics.Langlands.Crossing

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Spans
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Bind
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Comparisons through a patch label of joint rows

Rank by blocks, and separating blocks. Fixed d.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y : B.N}
local notation "R" => B.R.active.wr
local notation "Pu" => B.R.stored.Supports ⊥

local notation "K" => B.W.coeff
local notation "rk" => B.W.crk
local notation "ρ" => B.W.rank
local notation "ℓ" => Length.sb (len B.C)

local notation "L" => B.R.active.wl
variable {A C : B.N}

def leak (p : B.W.Mat A C) (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (u : B.W.Mat X Y) :=
  gap p f (L C u)

lemma leak_sub {p : B.W.Mat A C} (hp : Pu p)
    (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (u v : B.W.Mat X Y) :
    leak p (f - L A v) (u-v) = leak p f u := by
  have e := gap_add p (f - L A v) (L C (u-v)) (L A v) (L C v)
  rw [sub_add_cancel, ← Active.wl_add, sub_add_cancel, gap_outside hp, add_zero] at e
  exact e.symm

lemma ker_out (C : B.N) (u : B.W.Mat X Y) (d : ℝ) :
    ℓ (K (L C u) d).ker = ρ C * (max d 0 * ρ X - rk d u) := by
  have e := (len _).ker_add_rk (K (L C u) d)
  rw [← Wires.crk, B.R.crk_wl, B.W.len_eval, B.R.rank_tensor] at e
  linarith

variable {ι : Type} {P : ι → B.N}
variable (p : ∀ i, B.W.Mat A (P i)) (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y))
    (u : ι → B.W.Mat X Y) (d : ℝ) (s : Finset ι)

private lemma fee_eq :
    jointLoss (fun i => K (R (p i) X) d) (fun i => K (R (p i) Y) d)
        (K f d) (fun i => K (L (P i) (u i)) d) s =
      ∑ i ∈ s, rk d (leak (p i) f (u i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Wires.crk, leak, gap, B.W.coeff_sub, B.W.coeff_seq, B.W.coeff_seq]
  rfl

lemma compare_rows (size : ρ A = ∑ i ∈ s, ρ (P i)) :
    |rk d f - ∑ i ∈ s, ρ (P i) * rk d (u i)| ≤
      ℓ (knot p d s) * max (ρ X) (ρ Y) + ∑ i ∈ s, rk d (leak (p i) f (u i)) := by
  have size' : len B.C (B.W.eval d (A ⊗ₒ X)) =
      ∑ i ∈ s, len B.C (B.W.eval d (P i ⊗ₒ X)) := by
    simp only [B.W.len_eval, B.R.rank_tensor, size, Finset.sum_mul, Finset.mul_sum]
  have nn := (len _).sb_nonneg (knot p d s)
  have h := upper_squares (fun i => K (R (p i) X) d) (fun i => K (R (p i) Y) d)
    (K f d) (fun i => K (L (P i) (u i)) d) s
  have l := lower_squares (fun i => K (R (p i) X) d) (fun i => K (R (p i) Y) d)
    (K f d) (fun i => K (L (P i) (u i)) d) s size'
  simp only [fee_eq, ← knot.eq_def, knot_shift, ← Wires.crk.eq_def, B.R.crk_wl] at h l
  apply abs_le.mpr
  constructor
  · linarith only [l, mul_le_mul_of_nonneg_left (le_max_left (ρ X) (ρ Y)) nn]
  · linarith only [h, mul_le_mul_of_nonneg_left (le_max_right (ρ X) (ρ Y)) nn]

def branch (a : Finset ι) (i : ι) := ℓ ((K (p i) d).push (knot p d a))

lemma separate_rows [DecidableEq ι] (hp : ∀ i ∈ s, Pu (p i))
    (a : Finset ι) (i j : ι) (hi : i ∈ s) (hn : i ∉ insert j a) (ha : insert j a ⊆ s) :
    branch p d a i * ρ X ≤ branch p d (insert j a) i * ρ Y +
      ρ (P i) * (max d 0 * ρ X - rk d (u i - u j)) +
      ∑ i ∈ s, rk d (leak (p i) f (u i)) := by
  have h := separate (fun i => K (R (p i) X) d) (fun i => K (R (p i) Y) d)
    (K (f - L A (u j)) d) (fun i => K (L (P i) (u i - u j)) d) s a i j hi hn ha
    (by rw [sub_self, Active.wl_zero, B.W.coeff_zero])
  rw [fee_eq, ker_out, ← knot, ← knot, knot_push_shift, knot_push_shift] at h
  unfold branch
  refine h.trans (add_le_add_right (Finset.sum_le_sum (fun k hk => ?_)) _)
  rw [leak_sub (hp k hk)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

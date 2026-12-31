module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Two formal Laurent expansions

A little calculus of pairs of series. We express the sum of the coefficients
of a Laurent polynomial via a discrete primitive, for easy residue manipulations.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.Crossing

open Filter

abbrev Series := ℤ → ℤ

/-- Multiply by z^s. -/
def shift (s : ℤ) : Module.End ℤ Series where
  toFun f n := f (n-s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiply by (z-1)^k. -/
def diff (k : ℕ) : Module.End ℤ Series := (shift 1 - 1)^k

theorem shift_apply (s : ℤ) (f : Series) (n : ℤ) : shift s f n = f (n-s) := rfl

@[simp] theorem diff_zero (f : Series) : diff 0 f = f := by
  rw [diff, pow_zero]; rfl

theorem diff_add (k l : ℕ) (f : Series) : diff (k+l) f = diff k (diff l f) := by
  rw [diff, pow_add]; rfl

theorem diff_one (f : Series) (n : ℤ) : diff 1 f n = f (n-1) - f n := by
  rw [diff, pow_one]; rfl

theorem diff_succ (k : ℕ) (f : Series) (n : ℤ) :
    diff (k+1) f n = diff k f (n-1) - diff k f n := by
  rw [Nat.add_comm, diff_add, diff_one]

theorem diff_shift (k : ℕ) (s : ℤ) (f : Series) :
    diff k (shift s f) = shift s (diff k f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext n
    rw [diff_succ, ih, shift_apply, shift_apply, shift_apply, diff_succ,
      show n-1-s = n-s-1 by omega]

theorem shift_high {f : Series} {c : ℤ} (h : ∀ᶠ n in atTop, f n = c) (s : ℤ) :
    ∀ᶠ n in atTop, shift s f n = c :=
  (tendsto_atTop_add_const_right _ (-s) tendsto_id).eventually h

theorem shift_low {f : Series} {c : ℤ} (h : ∀ᶠ n in atBot, f n = c) (s : ℤ) :
    ∀ᶠ n in atBot, shift s f n = c :=
  (tendsto_atBot_add_const_right _ (-s) tendsto_id).eventually h

theorem diff_high {f : Series} (h : ∀ᶠ n in atTop, f n = 0) (k : ℕ) :
    ∀ᶠ n in atTop, diff k f n = 0 := by
  induction k with
  | zero => rwa [diff_zero]
  | succ k ih =>
    filter_upwards [shift_high ih 1, ih] with n h₁ h₂
    rw [shift_apply] at h₁
    rw [diff_succ, h₁, h₂, sub_self]

theorem diff_low {f : Series} (h : ∀ᶠ n in atBot, f n = 0) (k : ℕ) :
    ∀ᶠ n in atBot, diff k f n = 0 := by
  induction k with
  | zero => rwa [diff_zero]
  | succ k ih =>
    filter_upwards [shift_low ih 1, ih] with n h₁ h₂
    rw [shift_apply] at h₁
    rw [diff_succ, h₁, h₂, sub_self]

theorem diff_one_const {f g : Series} (e : diff 1 f = diff 1 g) {c : ℤ}
    (h : ∃ n, f n - g n = c) (n : ℤ) : f n - g n = c := by
  obtain ⟨b,hb⟩ := h
  induction n using Int.inductionOn' (b := b) with
  | zero => exact hb
  | succ k _ ih =>
    have := congrFun e (k+1)
    rw [diff_one, diff_one, add_sub_cancel_right] at this
    omega
  | pred k _ ih =>
    have := congrFun e k
    rw [diff_one, diff_one] at this
    omega

/-- Index by false for infinity, true for zero. -/
abbrev Duo := Bool → Series

def move (s : ℤ) (f : Duo) : Duo := fun i => shift s (f i)

/-- After multiplying by (z−1)^k the two series become a common Laurent
polynomial summing to c. -/
def Regular (f : Duo) (k : ℕ) (c : ℤ) : Prop :=
  ∃ p : Series, (∀ i, diff k (f i) = diff 1 p) ∧
    (∀ᶠ n in atTop, p n = 0) ∧ (∀ᶠ n in atBot, p n = c)

namespace Regular

variable {f g : Duo} {k l : ℕ} {c d : ℤ}

theorem residue (h : Regular f (k+1) c) (hf : ∀ᶠ n in atTop, f false n = 0)
    (hf' : ∀ᶠ n in atBot, f true n = 0) (n : ℤ) :
    diff k (f false) n - diff k (f true) n = c := by
  obtain ⟨p,hp,pt,pb⟩ := h
  simp only [Nat.add_comm k 1, diff_add] at hp
  have e : diff k (f false) n - p n = 0 := by
    apply diff_one_const (hp false)
    obtain ⟨m,e,e'⟩ := ((diff_high hf k).and pt).exists
    exact ⟨m, by rw [e,e',sub_self]⟩
  rw [sub_eq_zero.mp e]
  apply diff_one_const (hp true).symm
  obtain ⟨m,e',e''⟩ := ((diff_low hf' k).and pb).exists
  exact ⟨m, by rw [e',e'',sub_zero]⟩

theorem of_diff_eq (h : Regular f k c) (he : ∀ i, diff l (g i) = diff k (f i)) :
    Regular g l c := by
  obtain ⟨p,hp,tail⟩ := h
  exact ⟨p, fun i => (he i).trans (hp i), tail⟩

theorem zero (k : ℕ) : Regular 0 k 0 :=
  ⟨0, by simp, Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩

theorem add (h : Regular f k c) (h' : Regular g k d) : Regular (f+g) k (c+d) := by
  obtain ⟨p,hp,pt,pb⟩ := h
  obtain ⟨q,hq,qt,qb⟩ := h'
  refine ⟨p+q, by simp only [Pi.add_apply, map_add, hp, hq]; intro; trivial, ?_, ?_⟩
  · filter_upwards [pt,qt] with n e e'
    rw [Pi.add_apply,e,e',add_zero]
  · filter_upwards [pb,qb] with n e e'
    rw [Pi.add_apply,e,e']

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Duo} {c : ι → ℤ}
    (h : ∀ i, Regular (f i) k (c i)) : Regular (∑ i ∈ s, f i) k (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i) ih

theorem smul (h : Regular f k c) (x : ℤ) : Regular (x • f) k (x*c) := by
  obtain ⟨p,hp,pt,pb⟩ := h
  refine ⟨x • p, ?_, ?_, ?_⟩
  · intro i; rw [Pi.smul_apply, map_smul, map_smul, hp]
  · filter_upwards [pt] with n e
    rw [Pi.smul_apply, e, smul_zero]
  · filter_upwards [pb] with n e
    rw [Pi.smul_apply, e, smul_eq_mul]

theorem moved (h : Regular f k c) (s : ℤ) : Regular (move s f) k c := by
  obtain ⟨p,hp,pt,pb⟩ := h
  refine ⟨shift s p, ?_, shift_high pt s, shift_low pb s⟩
  intro i
  rw [move, diff_shift, hp, diff_shift]

theorem succ (h : Regular f k c) : Regular f (k+1) 0 := by
  obtain ⟨p,hp,pt,pb⟩ := h
  refine ⟨diff 1 p, ?_, diff_high pt 1, ?_⟩
  · intro i; rw [Nat.add_comm, diff_add, hp]
  · filter_upwards [shift_low pb 1, pb] with n e e'
    rw [shift_apply] at e
    rw [diff_one,e,e',sub_self]

theorem mono (h : Regular f k c) (hkl : k < l) : Regular f l 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact h.succ
  | succ _ _ ih => exact ih.succ

theorem constant (c : ℤ) : Regular (fun _ n => if n = 0 then c else 0) 0 c := by
  refine ⟨fun n => if n < 0 then c else 0, ?_, ?_, ?_⟩
  · intro i; rw [diff_zero]
    funext n
    rw [diff_one]
    dsimp only
    split_ifs <;> omega
  · filter_upwards [eventually_ge_atTop 0] with n hn using ite_eq_right (by omega)
  · filter_upwards [eventually_lt_atBot 0] with n hn using ite_eq_left hn

end Regular
end OAI.Combinatorics.Langlands.Crossing

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Axes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Shows
import Mathlib.Tactic.Linarith

/-!
Rectangular systems in length lattices. A binary projection along a spectator
is a literal splitting respected by *all* decreases in other coordinates.
This calculus will realize the slot manipulations of Synthetic I.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P] {i j : ℕ} {B C : Box P} {x y : P}

theorem add_cut (T B : Box P) (i) (x) :
    T + cut B i x = cut (T+B) i x := (add_sub_assoc ..).symm

theorem cut_plus (T B : Box P) (i) (x) :
    cut T i x + B = cut (T+B) i x := sub_add_eq_add_sub ..

def put (B : Box P) (i : ℕ) (x : P) := cut B i (B i - x)

theorem put_at (B : Box P) (i x) : put B i x i = x := by
  rw [put, cut_at, sub_sub_cancel]

theorem put_away (ne : i ≠ j) : put B i x j = B j := cut_away ne

theorem put_self (e : B i = x) : put B i x = B := by
  rw [put, e, sub_self, cut_zero]

theorem put_cut (B : Box P) (i x y) :
    cut (put B i x) i y = put B i (x-y) := by
  rw [put, put, ← cut_add, sub_sub_eq_add_sub]
  congr 1
  abel

theorem le_put [Lattice P] (h : B ≤ C) (q : B i ≤ x) :
    B ≤ put C i x := by
  intro j; rcases eq_or_ne i j with rfl|ne
  · rwa [put_at]
  rw [put_away ne]; exact h j

theorem put_le [Lattice P] (h : B ≤ C) (q : x ≤ C i) :
    put B i x ≤ C := by
  intro j; rcases eq_or_ne i j with rfl|ne
  · rwa [put_at]
  rw [put_away ne]; exact h j

theorem put_mono [Lattice P] (h : B ≤ C) (q : x ≤ y) :
    put B i x ≤ put C i y := by
  intro j; rcases eq_or_ne i j with rfl|ne
  · rwa [put_at, put_at]
  rw [put_away ne, put_away ne]; exact h j

variable [Fuel P] [Lattice P]

/-- `y` chosen complementary to `x`. -/
structure Glass (r : ℝ) (x y : P) : Prop where
  apart : Apart x y
  size : mass y = max (r - mass x) 0

theorem glass [Flowing P] (r : ℝ) (hx : 0 ≤ x) : ∃ y, Glass r x y := by
  obtain ⟨y,h,e⟩ := fresh hx (le_max_right (r - mass x) 0)
  exact ⟨y,h,e⟩

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L]

structure Rect (t : Weight) (W : Box P → L) : Prop where
  meet (B C : _) : W B ⊓ W C = W (B ⊓ C)
  len (B : _) : rk (W B) = (t.atBox B).vol

namespace Rect

variable {t : Weight} {W : Box P → L} (h : Rect t W)
include h

theorem mono : Monotone W := by
  intro B C bc
  rw [← inf_eq_left, h.meet, inf_eq_left.mpr bc]

variable [IsOrderedAddMonoid P]

theorem shift (B : Box P) : Rect (t.atBox B) (fun C => W (B+C)) := by
  constructor
  · intro C D
    rw [h.meet, add_inf]
  intro C
  rw [h.len, Weight.atBox_add]

theorem below (hx : 0 ≤ x) : W (cut B i x) ≤ W B := h.mono (cut_le hx)

theorem trace (le : B ≤ C) (d : Apart (C i - B i) x) :
    W B ⊓ W (cut C i x) = W (cut B i x) := by rw [h.meet, cut_trace le d]

theorem trace' (le : B ≤ C) (e : B i = C i) (hx : 0 ≤ x) :
    W B ⊓ W (cut C i x) = W (cut B i x) := by rw [h.meet, cut_trace' le e hx]

theorem split (d : Apart x y) :
    W (cut B i x) ⊓ W (cut B i y) = W (cut B i (x+y)) := by
  rw [h.meet, cut_split d]

theorem pair (ne : i ≠ j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    W (cut B i x) ⊓ W (cut B j y) = W (cut (cut B i x) j y) := by
  rw [h.meet, cut_pair ne hx hy]

theorem fee (hx : 0 ≤ x) :
    gap (W B) (W (cut B i x)) =
      (max ((t.atBox B).w i) 0 - max ((t.atBox B).w i - mass x) 0) *
      (t.atBox B).coeff {i} := by
  rw [gap, inf_eq_right.mpr (h.below hx), h.len, h.len, Weight.vol_one _ i, Weight.vol_cut, sub_mul]

variable [Flowing P]

theorem fee_le (hx : 0 ≤ x) :
    gap (W B) (W (cut B i x)) ≤ mass x * (t.atBox B).coeff {i} := by
  rw [h.fee hx]
  refine mul_le_mul_of_nonneg_right ?_ (Weight.coeff_nn ..)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left ((t.atBox B).w i - mass x) 0])
    (add_nonneg (money hx) (le_max_right ..))

theorem crt (d : Apart x y) (q : mass x + mass y ≤ (t.atBox B).w i) :
    W (cut B i x) ⊔ W (cut B i y) = W B := by
  refine eq_of_le_of_rk_ge (sup_le (h.below d.left) (h.below d.right)) ?_
  have h1 := money d.left; have h2 := money d.right
  have s := rk_sup_add_rk_inf (W (cut B i x)) (W (cut B i y))
  rw [h.split d, h.len, h.len, h.len, Weight.vol_cut, Weight.vol_cut, Weight.vol_cut,
    map_add, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)] at s
  rw [h.len, Weight.vol_one _ i, max_eq_left (by linarith)]
  linarith

variable [OrderBot L] [Valley L]

omit [IsOrderedAddMonoid P] [Flowing P] in
theorem dies (q : (t.atBox B).w i ≤ 0) : W B = ⊥ := by
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [h.len, Weight.vol_one _ i, max_eq_right q, zero_mul, Valley.zero]

omit [IsOrderedAddMonoid P] [Flowing P] in
theorem zero (q : (t.atBox B).w i ≤ mass x) : W (cut B i x) = ⊥ :=
  h.dies (i := i) (by rw [Weight.w_cut]; exact sub_nonpos.mpr q)

omit [Flowing P] in
theorem disjoint (d : Apart x y) (q : (t.atBox B).w i ≤ mass x + mass y) :
    Disjoint (W (cut B i x)) (W (cut B i y)) := by
  rw [disjoint_iff, h.split d]
  exact h.zero (by rwa [map_add])

theorem span (g : Glass ((t.atBox B).w i) x y) :
    W (cut B i x) ⊔ W (cut B i y) = W B := by
  rcases le_total (mass x) ((t.atBox B).w i) with e|e
  · exact h.crt g.apart (by rw [g.size, max_eq_left (sub_nonneg.mpr e)]; linarith)
  rw [h.zero e, bot_sup_eq]
  refine eq_of_le_of_rk_ge (h.below g.apart.right) ?_
  rw [h.len, h.len, Weight.vol_one _ i, Weight.vol_cut,
    g.size, max_eq_right (sub_nonpos.mpr e), sub_zero]

omit [Flowing P] in
theorem clear (g : Glass ((t.atBox B).w i) x y) :
    Disjoint (W (cut B i y)) (W (cut B i x)) :=
  h.disjoint g.apart.symm (by rw [g.size, ← sub_le_iff_le_add]; exact le_max_left ..)

/-- Shows the smaller block via projection modulo the cut. -/
theorem shows (g : Glass ((t.atBox C).w i) x y) (le : B ≤ C) (e : B i = C i) :
    Shows (W (cut C i x)) (W (cut C i y)) (W B) (W (cut B i y)) :=
  ⟨h.clear g, h.mono (cut_mono le), h.below g.apart.right, by
    have f : Glass ((t.atBox B).w i) x y := by rwa [t.w_congr e]
    exact (h.span f).ge.trans (sup_le ((h.mono (cut_mono le)).trans le_sup_right)
      le_sup_left)⟩

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

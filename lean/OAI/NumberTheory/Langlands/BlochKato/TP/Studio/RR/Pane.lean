module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rectangle
import Mathlib.Tactic.Linarith

/-!
Rectangle tests (pane): subdivision, pullback.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR


section

variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {a b x y z w : L}

theorem Shows.pull (h : Shows b a z x) (k : Shows b a w y) :
    z ⊓ (w ⊔ b) = (z ⊓ w) ⊔ (z ⊓ b) := by
  apply le_antisymm
  · refine (h.inf k.add_den).split.ge.trans (sup_le_sup (h.inf k).lift ?_)
    exact inf_le_inf_right _ inf_le_left
  exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

theorem Shows.coords (h : Shows b a z x) (k : Shows b a w y) :
    (z ⊔ b) ⊓ (w ⊔ b) = (z ⊓ w) ⊔ b := by
  have u := (h.add_den.inf k.add_den).den
  rw [sup_eq_left.mpr (le_inf le_sup_right le_sup_right), ← (h.inf k).den] at u
  exact u

end

variable {L P : Type*} [ConditionallyCompleteLattice L] [AddCommGroup P]

def pane (W : Box P → L) (B : Box P) (i j : ℕ) (x y : P) :=
  W (cut B i x) ⊔ W (cut B j y)

variable {W : Box P → L} {B C : Box P} {i j k : ℕ} {x y z : P}

theorem pane_swap (W : Box P → L) (B i j x y) :
    pane W B i j x y = pane W B j i y x := sup_comm ..

theorem paneL : W (cut B i x) ≤ pane W B i j x y := le_sup_left

theorem paneR : W (cut B j y) ≤ pane W B i j x y := le_sup_right

namespace Rect

variable [Ranked L] [Fuel P] [Lattice P] [IsOrderedAddMonoid P]
  {t : Weight} (h : Rect t W)
include h

theorem pane_le (hx : 0 ≤ x) (hy : 0 ≤ y) : pane W B i j x y ≤ W B :=
  sup_le (h.below hx) (h.below hy)

theorem pane_mono (le : B ≤ C) : pane W B i j x y ≤ pane W C i j x y :=
  sup_le_sup (h.mono (cut_mono le)) (h.mono (cut_mono le))

theorem pane_anti {X Y} (u : x ≤ X) (v : y ≤ Y) :
    pane W B i j X Y ≤ pane W B i j x y :=
  sup_le_sup (h.mono (cut_anti u)) (h.mono (cut_anti v))

variable [Flowing P]

theorem pair_fee_le (ne : i ≠ j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap (W (cut B i x)) (W (cut B j y)) ≤
      max ((t.atBox B).w i - mass x) 0 * mass y * (t.atBox B).coeff {i,j} := by
  have q : gap (W (cut B i x)) (W (cut B j y)) =
      gap (W (cut B i x)) (W (cut (cut B i x) j y)) := by
    rw [gap, gap, h.pair ne hx hy, inf_eq_right.mpr (h.below hy)]
  rw [q]
  apply (h.fee_le hy).trans
  rw [Weight.coeff_split _ (by simpa using (show i ≠ j from ne) : i ∉ ({j} : Finset ℕ)),
    Weight.w_cut, Weight.coeff_cut _ (Finset.mem_insert_self ..), mul_left_comm, mul_assoc]

variable [OrderBot L] [Valley L]

theorem pane_split (ne : i ≠ j) (d : Apart x z) (hy : 0 ≤ y) :
    pane W B i j x y ⊓ pane W B i j z y = pane W B i j (x+z) y := by
  obtain ⟨_,g⟩ := glass ((t.atBox B).w j) hy
  unfold pane
  rw [(h.shows g (cut_le d.left) (cut_away ne)).coords
    (h.shows g (cut_le d.right) (cut_away ne)), h.split d]

theorem pane_split' (ne : i ≠ j) (hx : 0 ≤ x) (d : Apart y z) :
    pane W B i j x y ⊓ pane W B i j x z = pane W B i j x (y+z) := by
  simp only [pane_swap W B i j]
  exact h.pane_split ne.symm d hx

private theorem pane_fixed (ne : i ≠ j) (le : B ≤ C)
    (dx : Apart (C i - B i) x) (hy : 0 ≤ y) (e : B j = C j) :
    W B ⊓ pane W C i j x y = pane W B i j x y := by
  obtain ⟨_,g⟩ := glass ((t.atBox C).w j) hy
  unfold pane
  rw [(h.shows g le e).pull (h.shows g (cut_le dx.right) (cut_away ne)),
    h.trace le dx, h.trace' le e hy]

theorem pane_trace (ne : i ≠ j) (le : B ≤ C)
    (dx : Apart (C i - B i) x) (dy : Apart (C j - B j) y) :
    W B ⊓ pane W C i j x y = pane W B i j x y := by
  let D := put B i (C i)
  have bd : B ≤ D := le_put le_rfl (le i)
  have dc : D ≤ C := put_le le le_rfl
  have di : D i = C i := put_at ..
  have dj : D j = B j := put_away ne
  rw [pane_swap, ← inf_eq_left.mpr (h.mono bd), inf_assoc,
    h.pane_fixed ne.symm dc (by rwa [dj]) dx.right di, pane_swap,
    h.pane_fixed ne bd (by rwa [di]) dy.right dj.symm]

theorem showsPane {u} (ik : i ≠ k) (jk : j ≠ k)
    (g : Glass ((t.atBox C).w k) z u) (le : B ≤ C) (e : B k = C k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Shows (W (cut C k z)) (W (cut C k u))
      (pane W B i j x y) (pane W (cut B k u) i j x y) := by
  unfold pane
  rw [cut_comm B k i, cut_comm B k j]
  exact (h.shows g ((cut_le hx).trans le) ((cut_away ik).trans e)).sup
    (h.shows g ((cut_le hy).trans le) ((cut_away jk).trans e))

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

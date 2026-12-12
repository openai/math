module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import Mathlib.Order.ModularLattice

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Nonstandard
variable [M : World] [Arith M]

/-- A strictly increasing valuation. -/
class ValuedOrder (X : Type*) [Lattice X] where
  ht : X → ★ ℝ
  ht_strict : StrictMono ht
  balance (x y : X) : ht (x ⊓ y) + ht (x ⊔ y) = ht x + ht y

export ValuedOrder (ht ht_strict)

variable {X : Type*} [Lattice X] [ValuedOrder X]

def gap (x y : X) := ht (x ⊔ y) - ht y

variable {x y z : X}

@[gcongr] lemma ht_mono : Monotone (ht : X → _) := ht_strict.monotone

lemma eq_of_ht_le (h : x ≤ y) (g : ht y ≤ ht x) : x = y :=
  by_contra fun p => (ht_strict (lt_of_le_of_ne h p)).not_ge g

lemma gap_via_sup (x y : X) : gap x y = ht (x ⊔ y) - ht y := rfl

lemma gap_via_inf (x y : X) : gap x y = ht x - ht (x ⊓ y) := by
  rw [gap]; linarith only [ValuedOrder.balance x y]

lemma ht_sup (x y : X) : ht (x ⊔ y) = gap x y + ht y := (sub_add_cancel ..).symm

lemma ht_inf (x y : X) : ht (x ⊓ y) = ht x - gap x y := by rw [gap_via_inf,sub_sub_cancel]

lemma gap_sub (x y : X) : gap x y - gap y x = ht x - ht y := by
  rw [gap,gap,sup_comm]; ring

lemma gap_nonneg (x y : X) : 0 ≤ gap x y := sub_nonneg.mpr (ht_mono le_sup_right)

lemma gap_of_le (h : x ≤ y) : gap y x = ht y - ht x := by rw [gap,sup_eq_left.mpr h]

@[simp] lemma gap_zero : gap x y = 0 ↔ x ≤ y := by
  rw [gap, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_ht_le le_sup_right h.le).symm, congrArg ht⟩

@[simp] lemma gap_self (x : X) : gap x x = 0 := gap_zero.mpr le_rfl

lemma gap_mono_left (h : x ≤ y) (z : X) : gap x z ≤ gap y z := by
  rw [gap,gap]; gcongr

lemma gap_anti_right (h : x ≤ y) (z : X) : gap z y ≤ gap z x := by
  rw [gap_via_inf,gap_via_inf]; gcongr

@[gcongr] lemma gap_mono {x' y' : X} (h : x ≤ x') (k : y' ≤ y) : gap x y ≤ gap x' y' :=
  (gap_mono_left h _).trans (gap_anti_right k _)

lemma gap_inf_right_eq (h : x ≤ z) (y : X) : gap x (y ⊓ z) = gap x y := by
  rw [gap_via_inf,gap_via_inf,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans h)]

lemma gap_sup_left_eq (h : z ≤ y) (x : X) : gap (x ⊔ z) y = gap x y := by
  rw [gap,gap,sup_assoc,sup_eq_right.mpr h]

lemma gap_inf (x y z : X) : gap (x ⊓ z) (y ⊓ z) ≤ gap x y :=
  (gap_inf_right_eq inf_le_right y).trans_le (gap_mono_left inf_le_left _)

lemma gap_sup (x y z : X) : gap (x ⊔ z) (y ⊔ z) ≤ gap x y :=
  (gap_sup_left_eq le_sup_right _).trans_le (gap_anti_right le_sup_left _)

lemma gap_triangle (x y z : X) : gap x z ≤ gap x y + gap y z := by
  have h := gap_anti_right (le_sup_left (a := y) (b := z)) x
  have e : ht (x ⊔ z) ≤ ht (x ⊔ (y ⊔ z)) := ht_mono (sup_le_sup le_rfl le_sup_right)
  unfold gap at *
  linarith

lemma ValuedOrder.modular : IsModularLattice X where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    have l : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup le_rfl inf_le_left) (sup_le h inf_le_right)
    refine (eq_of_ht_le l ?_).ge
    rw [ht_inf, ht_sup, ht_sup, gap_inf_right_eq h, ht_inf,
      sup_comm x, gap_sup_left_eq h]
    exact le_of_eq (by ring)

end OAI.AlgebraicGeometry.ZilberPink.Grid

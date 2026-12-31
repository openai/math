module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence

/-!
# Transitions to and from the unshifted object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X Y : R.C} {a b c : ℝ}

/-- Transition from shift a (nonpositive) to the original. -/
def lower (a : ℝ) (X : R.C) : Mor (v.shift a X) X :=
  v.trans a 0 X ≫ₐ (v.shiftUnit X).hom

/-- Transition from the original to shift a (nonnegative). -/
def raise (a : ℝ) (X : R.C) : Mor X (v.shift a X) :=
  (v.shiftUnit X).inv ≫ₐ v.trans 0 a X

@[simp] theorem lower_zero (X : R.C) : v.lower 0 X = (v.shiftUnit X).hom := by simp [lower]

@[simp] theorem raise_zero (X : R.C) : v.raise 0 X = (v.shiftUnit X).inv := by simp [raise]

theorem lower_nat (a : ℝ) (f : Mor X Y) :
    (v.shift a).map f ≫ₐ v.lower a Y = v.lower a X ≫ₐ f := by
  rw [lower, lower, raₐ% (v.trans_nat a 0 f), v.shiftUnit_nat, Mor.seq_assoc]

theorem raise_nat (a : ℝ) (f : Mor X Y) :
    f ≫ₐ v.raise a Y = v.raise a X ≫ₐ (v.shift a).map f := by
  apply (v.shiftUnit X).hom_epic.cancel.mp
  rw [raise, raise, Mor.seq_assoc (v.shiftUnit X).inv,
    ← raₐ% (v.shiftUnit_nat f)]
  simp [v.trans_nat]

theorem lower_eq_zero (ha : 0 ≤ a) :
    v.lower (-a) X = 0 ↔ v.Killed a X := by
  rw [lower, v.killed_iff_trans ha (neg_add_cancel a),
    ← (v.shiftUnit X).hom_monic.cancel (f := v.trans _ _ X), Mor.zero_seq]

theorem raise_eq_zero (ha : 0 ≤ a) :
    v.raise a X = 0 ↔ v.Killed a X := by
  rw [raise, v.killed_iff_trans ha (zero_add a),
    ← (v.shiftUnit X).inv_epic.cancel (g := v.trans _ _ X), Mor.seq_zero]

theorem lower_shift (h : a + b = c) (hb : b ≤ 0) (X : R.C) :
    v.lower b (v.shift a X) = (v.shiftMul h X).hom ≫ₐ v.trans c a X := by
  rw [← v.trans_shift h (add_zero a) hb, v.shiftMul_add_zero, lower]

theorem shift_lower (h : a + b = c) (ha : a ≤ 0) (X : R.C) :
    (v.shift b).map (v.lower a X) = (v.shiftMul h X).hom ≫ₐ v.trans c b X := by
  rw [← v.shift_trans h (zero_add b) ha, v.shiftMul_zero_add, lower, AF.map_seq]

theorem raise_shift (h : a + b = c) (hb : 0 ≤ b) (X : R.C) :
    v.raise b (v.shift a X) ≫ₐ (v.shiftMul h X).hom = v.trans a c X := by
  rw [raise, Mor.seq_assoc, v.trans_shift (add_zero a) h hb, v.shiftMul_add_zero]
  simp

theorem shift_raise (h : a + b = c) (ha : 0 ≤ a) (X : R.C) :
    (v.shift b).map (v.raise a X) ≫ₐ (v.shiftMul h X).hom = v.trans b c X := by
  rw [raise, AF.map_seq, Mor.seq_assoc, v.shift_trans (zero_add b) h ha,
    v.shiftMul_zero_add, ← Mor.seq_assoc, ← AF.map_seq]
  simp

theorem trans_lower (ha : a ≤ b) (hb : b ≤ 0) (X : R.C) :
    v.trans a b X ≫ₐ v.lower b X = v.lower a X := by
  rw [lower, lower, ← Mor.seq_assoc, v.trans_seq_trans ha hb]

theorem raise_trans (ha : 0 ≤ a) (hb : a ≤ b) (X : R.C) :
    v.raise a X ≫ₐ v.trans a b X = v.raise b X := by
  rw [raise, raise, Mor.seq_assoc, v.trans_seq_trans ha hb]

theorem lower_raise (ha : a ≤ 0) (hb : 0 ≤ b) (X : R.C) :
    v.lower a X ≫ₐ v.raise b X = v.trans a b X := by
  rw [lower, raise, Mor.seq_assoc, ← Mor.seq_assoc (v.shiftUnit X).hom]
  simp [v.trans_seq_trans ha hb]

theorem lower_lower (h : a + b = c) (ha : a ≤ 0) (hb : b ≤ 0) (X : R.C) :
    v.lower b (v.shift a X) ≫ₐ v.lower a X = (v.shiftMul h X).hom ≫ₐ v.lower c X := by
  rw [v.lower_shift h hb, Mor.seq_assoc, v.trans_lower (h ▸ add_le_of_nonpos_right hb) ha]

theorem raise_raise (h : a + b = c) (ha : 0 ≤ a) (hb : 0 ≤ b) (X : R.C) :
    v.raise a X ≫ₐ v.raise b (v.shift a X) ≫ₐ (v.shiftMul h X).hom = v.raise c X := by
  rw [v.raise_shift h hb, v.raise_trans ha (h ▸ le_add_of_nonneg_right hb)]

theorem lower_tensor (a : ℝ) (X Y : R.C) :
    v.lower a (X ⊗ₒ Y) = (tAssoc X Y _).hom ≫ₐ X ◁ₐ v.lower a Y := by
  rw [lower, lower, v.shiftUnit_tensor]
  rw (transparency := .instances) [wl_seq, raₐ% (v.trans_tensor a 0 X Y)]

theorem raise_tensor (a : ℝ) (X Y : R.C) :
    v.raise a (X ⊗ₒ Y) ≫ₐ (tAssoc X Y _).hom = X ◁ₐ v.raise a Y := by
  apply (v.shiftUnit (X ⊗ₒ Y)).hom_epic.cancel.mp
  rw [raise, raise, Mor.seq_assoc]
  simp only [IsoA.hom_inv_seq]
  rw (transparency := .instances) [v.trans_tensor, v.shiftUnit_tensor, Mor.seq_assoc,
    ← wl_seq, IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

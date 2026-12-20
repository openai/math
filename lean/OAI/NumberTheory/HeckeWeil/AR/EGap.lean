module

public import OAI.NumberTheory.HeckeWeil.AR.Extended

/-!
# Extended gaps and distance

Elementary arithmetic on an `ELat`, like `Gap` and `Shift` for ordinary gaps.
Also symmetry of distance and zero on the diagonal; next `ExtendedAPI`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

namespace ELat
open scoped ENNReal

variable {X : Type*} [ELat X]

@[simp] lemma eGap_self (x : X) : eGap x x = 0 := eGap_zero.mpr le_rfl

lemma eGap_mono_left {x y : X} (h : x ≤ y) (z : X) : eGap x z ≤ eGap y z := by
  rw [← eGap_sup x, ← eGap_sup y, eGap_chain le_sup_right (sup_le_sup h le_rfl)]
  exact le_add_self

lemma eGap_anti_right (x : X) {y z : X} (h : y ≤ z) : eGap x z ≤ eGap x y := by
  rw [← eGap_inf x, ← eGap_inf x y, eGap_chain (inf_le_inf le_rfl h) inf_le_left]
  exact le_self_add

lemma eGap_mono {x y z w : X} (hx : x ≤ y) (hz : w ≤ z) : eGap x z ≤ eGap y w :=
  (eGap_mono_left hx z).trans (eGap_anti_right y hz)

lemma eGap_triangle (x y z : X) : eGap x z ≤ eGap x y + eGap y z := by
  calc
    _ ≤ eGap x (x ⊓ y ⊓ z) := eGap_anti_right _ inf_le_right
    _ = eGap x y + eGap (x ⊓ y) z := by
      rw [eGap_chain (show x ⊓ y ⊓ z ≤ x ⊓ y from inf_le_left) inf_le_left,
        eGap_inf, eGap_inf]
    _ ≤ _ := add_le_add le_rfl (eGap_mono_left inf_le_right _)

lemma eGap_inf_right_le (x y z : X) : eGap (x ⊓ z) (y ⊓ z) ≤ eGap x y := by
  rw [← eGap_inf]
  have : x ⊓ z ⊓ (y ⊓ z) = x ⊓ z ⊓ y := by
    rw [inf_comm y, ← inf_assoc, inf_right_idem]
  rw [this, eGap_inf]
  exact eGap_mono_left inf_le_left _

lemma eGap_sup_right_le (x y z : X) : eGap (x ⊔ z) (y ⊔ z) ≤ eGap x y := by
  rw [← eGap_sup, sup_assoc, sup_comm y, sup_left_idem, eGap_sup]
  exact eGap_anti_right _ le_sup_right

lemma eD1_comm (x y : X) : eD1 x y = eD1 y x := add_comm ..

@[simp] lemma eD1_self (x : X) : eD1 x x = 0 := by simp [eD1]

@[simp] lemma eD1_zero {x y : X} : eD1 x y = 0 ↔ x = y := by
  simp [eD1, eGap_zero, ← le_antisymm_iff]

lemma eGap_le_eD1 (x y : X) : eGap x y ≤ eD1 x y := le_self_add

lemma eD1_triangle (x y z : X) : eD1 x z ≤ eD1 x y + eD1 y z := by
  unfold eD1
  refine (add_le_add (eGap_triangle x y z) (eGap_triangle z y x)).trans ?_
  exact le_of_eq (by ac_rfl)

@[simp] lemma move_le_move_iff {x y : X} {s : ℝ} : move x s ≤ move y s ↔ x ≤ y := by
  rw [← eGap_zero, eGap_move, eGap_zero]

lemma move_mono (s : ℝ) : Monotone (fun x : X => move x s) :=
  fun _ _ h => move_le_move_iff.mpr h

@[simp] lemma move_move_neg (x : X) (s : ℝ) : move (move x s) (-s) = x := by
  rw [move_move, add_neg_cancel, move_zero]

@[simp] lemma move_neg_move (x : X) (s : ℝ) : move (move x (-s)) s = x := by
  rw [move_move, neg_add_cancel, move_zero]

def moveIso (s : ℝ) : X ≃o X where
  toFun x := move x s
  invFun x := move x (-s)
  left_inv _ := move_move_neg ..
  right_inv _ := move_neg_move ..
  map_rel_iff' := move_le_move_iff

lemma move_inf (x y : X) (s : ℝ) : move (x ⊓ y) s = move x s ⊓ move y s :=
  (moveIso s).map_inf ..

lemma move_sup (x y : X) (s : ℝ) : move (x ⊔ y) s = move x s ⊔ move y s :=
  (moveIso s).map_sup ..

lemma eGap_move_left (x y : X) (s : ℝ) :
    eGap (move x s) y = eGap x (move y (-s)) := by
  rw [← eGap_move _ _ (-s), move_move_neg]

lemma eGap_move_self_eq (x : X) (s : ℝ) :
    eGap (move x s) x = ENNReal.ofReal (mass X * s) := by
  rcases le_total 0 s with hs | hs
  · exact eGap_move_self x hs
  · rw [ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos mass_nonneg hs), eGap_zero]
    exact (monotone_move x hs).trans_eq (move_zero x)

lemma antitone_eCall (x y : X) : Antitone (eCall x y) :=
  fun _ _ h => eGap_anti_right _ (monotone_move x h)

open MeasureTheory Set

lemma eD_comm (x y : X) : eD x y = eD y x := by
  unfold eD eDsq
  simp_rw [add_comm (eCall x y _)]

@[simp] lemma eD_self (x : X) : eD x x = 0 := by
  have hzero : ∀ᵐ s ∂(volume.restrict (Ioi 0)), eCall x x s + eCall x x s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h : x ≤ move x s := (move_zero x).symm.trans_le (monotone_move x (le_of_lt hs))
    simp [eCall, eGap_zero.mpr h]
  simp [eD, eDsq, lintegral_congr_ae hzero]

lemma sq_eD (x y : X) : eD x y ^ 2 = eDsq x y := by
  rw [eD, ← ENNReal.rpow_mul_natCast]
  norm_num

end OAI.NumberTheory.HeckeWeil.AR.ELat

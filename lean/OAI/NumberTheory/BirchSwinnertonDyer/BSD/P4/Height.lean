module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!
# Height and the low predicate

Height is the maximum of one and all pole weights.
Low objects are the geometric minuscule systems with local control
(shorter than "effective and Gaussian isomorphic to a split 1-motive").
The distinction allows a wider class of twists and marks to be
discussed separately.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


theorem Coeff.IsLow.isPrimary {A : Coeff} (h : A.IsLow) : A.IsPrimary := by
  exact Coeff.primary_of_low_internal h

namespace Primary

variable (V : Primary)

@[expose] def Low : Prop := V.obj.IsLow

lemma has_height : ∃ n : ℕ, 1 ≤ n ∧ V.obj.DRWeights 0 n := by
  exact Coeff.primary_bound_internal V

open Classical

/-- Least *positive* upper bound on pole weights. -/
def height : ℕ := Nat.find V.has_height

lemma one_le_height : 1 ≤ V.height :=
  (Nat.find_spec V.has_height).1

lemma height_pos : 0 < V.height := V.one_le_height

lemma height_spec : V.obj.DRWeights 0 V.height :=
  (Nat.find_spec V.has_height).2

lemma height_le {n : ℕ} (hn : 1 ≤ n) (hw : V.obj.DRWeights 0 n) : V.height ≤ n :=
  Nat.find_min' V.has_height ⟨hn, hw⟩

lemma height_le_iff {n : ℕ} (hn : 1 ≤ n) : V.height ≤ n ↔ V.obj.DRWeights 0 n := by
  refine ⟨fun h => ?_, V.height_le hn⟩
  exact V.height_spec.mono le_rfl (Int.ofNat_le.mpr h)

lemma height_eq_one : V.height = 1 ↔ V.obj.DRWeights 0 1 := by
  rw [le_antisymm_iff, and_iff_left V.one_le_height]
  exact V.height_le_iff le_rfl

namespace Low
variable {V}

lemma isLow (h : V.Low) : V.obj.IsLow := h

lemma effective (h : V.Low) : V.obj.Effective :=
  h.isLow.effective

lemma drWeights (h : V.Low) : V.obj.DRWeights 0 1 :=
  h.effective.drWeights

lemma height (h : V.Low) : V.height = 1 :=
  V.height_eq_one.mpr h.drWeights

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Low

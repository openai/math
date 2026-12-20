module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Atom
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Window deviations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet


local notation "D" => WallDom.rat

/-- Window width as deviation. -/
abbrev offset (s : Finset ℕ) (A : HMat ℕ) := -HMat.diagId s + A

variable {s t : Finset ℕ} {A B : HMat ℕ}

theorem valid_union (hA : (D s).Valid A) (hB : (D t).Valid B) :
    (D (s ∪ t)).Valid (A+B) :=
  (hA.mono Finset.subset_union_left).add (hB.mono Finset.subset_union_right)

theorem offset_valid (h : (D s).Valid A) : (D s).Valid (offset s A) :=
  (WallDom.valid_diagId s false).neg.add h

theorem offset_on (h : (D s).Valid A) : (offset s A).On s := (offset_valid h).1

theorem offset_width (h : (D s).Valid A) : Width (offset s A) := (offset_valid h).2

theorem offset_union (d : Disjoint s t) (A B) :
    offset (s ∪ t) (A+B) = offset s A + offset t B := by
  unfold offset
  rw [HMat.diagId_union d,neg_add,add_add_add_comm]

theorem offset_add (s) (A B) : offset s (A+B) = offset s A + B := (add_assoc ..).symm

theorem offset_empty : offset ∅ 0 = 0 := by simp [offset]

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

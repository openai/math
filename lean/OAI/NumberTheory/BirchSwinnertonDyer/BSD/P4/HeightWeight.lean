module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight

/-!
# Bounds on weights
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

lemma Primary.hi_le_of_one (A : Primary) (h : A.obj.DRWeights 0 1) : A.hi ≤ 1 := by
  simpa only [A.height_eq_one.mpr h, Nat.cast_one] using A.hi_le_height

namespace Letter

variable (p : Nat.Primes) (a : Letter)

lemma poleHeight_eq : a.poleHeight = max (-a.lo) a.hi := by
  have h : -(a.prim.lo : ℝ) ≤ a.prim.hi :=
    (neg_nonpos.mpr (by exact_mod_cast a.prim.lo_nonneg)).trans a.poleHeight_nonneg
  unfold poleHeight hi lo hiInt loInt
  split
  · rw [Int.cast_neg, neg_neg, Int.cast_neg, max_eq_left h]
  · rw [max_eq_right h]

lemma hi_le_poleHeight : a.hi ≤ a.poleHeight := by
  rw [poleHeight_eq]; exact le_max_right ..

lemma neg_poleHeight_le_lo : -a.poleHeight ≤ a.lo := by
  rw [neg_le,poleHeight_eq]; exact le_max_left ..

lemma abs_mean_le_poleHeight : |a.mean p| ≤ a.poleHeight :=
  abs_le.mpr ⟨a.neg_poleHeight_le_lo.trans (a.lo_le_mean p), (a.mean_le_hi p).trans a.hi_le_poleHeight⟩

end Letter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

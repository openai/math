module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Deck


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Matrix

variable {n : ℕ}

/-- Normalized Schatten-4 norm. -/
def fourth (A : Sq n) : ℝ := Real.sqrt (hs (A * Aᴴ))

/-- Sum of a rank-r and a nuclear-η error. The rank budget r is absolute
(not relative), the nuclear norm normalized as throughout. -/
def Blurs (A : Sq n) (r η : ℝ) : Prop :=
  ∃ U : Sq n, (U.rank : ℝ) ≤ r ∧ nuclear (A - U) ≤ η

namespace Deck

theorem rank_add_le (A B : Sq n) : (A+B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg (A : Sq n) : (-A).rank = A.rank := by
  unfold rank
  rw [show (-A).mulVecLin = -A.mulVecLin by ext; simp, LinearMap.range_neg]

theorem rank_sub_le (A B : Sq n) : (A-B).rank ≤ A.rank + B.rank := by
  simpa [sub_eq_add_neg, rank_neg] using rank_add_le A (-B)

theorem rank_smul_le (c : ℂ) (A : Sq n) : (c • A).rank ≤ A.rank := by
  simpa using rank_mul_le_right (c • (1 : Sq n)) A

theorem rank_sum_le {ι : Type*} (s : Finset ι) (F : ι → Sq n) :
    (∑ i ∈ s, F i).rank ≤ ∑ i ∈ s, (F i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end Deck
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

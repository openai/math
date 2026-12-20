module
public import OAI.NumberTheory.BSD.C12.QBasis

public noncomputable section

open scoped Quaternion RealInnerProductSpace
namespace OAI.NumberTheory.BSD

lemma qb_sum_conj (x : ℍ) : ∑ i, star (qb i) * x * qb i = (4 : ℍ) * x.re := by
  rw [Fin.sum_univ_four, qb_zero, qb_one, qb_two, qb_three]
  rw [show (4 : ℍ) = 1 + 1 + 1 + 1 from by norm_num]
  ext <;> simp
  ring

lemma qb_sum_conj' (x : ℍ) : ∑ i, qb i * x * star (qb i) = (4 : ℍ) * x.re := by
  rw [← qb_sum_conj]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_qb]
  split
  · subst i
    rw [qb_zero]
  · rw [mul_neg, neg_mul, neg_mul]

end OAI.NumberTheory.BSD

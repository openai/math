module
public import Mathlib.Analysis.Quaternion

/-!
# Coordinate quaternions

`OAI.NumberTheory.BSD.qb` is the standard real orthonormal basis of quaternions in order
$1,i,j,k$. Some useful existing API:

* `qb.norm_eq_one`, `qb.inner_eq_ite`, `qb.sum_repr'`,
  `qb.sum_inner_mul_inner`;
* `Quaternion.inner_def`, `Quaternion.coe_commutes`,
  `Quaternion.star_mul_self`, `Quaternion.self_mul_star`.

No simp lemmas are added in this file. For abstract computations on real parts
and inner products, `simp` tends to expand too aggressively; `simp only` is useful.
-/

public noncomputable section
open scoped Quaternion RealInnerProductSpace
namespace OAI.NumberTheory.BSD

/-- The basis $1,i,j,k$, indexed starting at 0. -/
def qb : OrthonormalBasis (Fin 4) ℝ ℍ :=
  ⟨Quaternion.linearIsometryEquivTuple⟩

lemma qb_zero : qb 0 = 1 := by
  simp [qb]
  ext <;> simp

lemma qb_one : qb 1 = ⟨0, 1, 0, 0⟩ := by simp [qb]

lemma qb_two : qb 2 = ⟨0, 0, 1, 0⟩ := by simp [qb]

lemma qb_three : qb 3 = ⟨0, 0, 0, 1⟩ := by simp [qb]

lemma qb_one_complex : qb 1 = (Complex.I : ℍ) := by rw [qb_one]; rfl

lemma qb_sq (i : Fin 4) : qb i ^ 2 = if i = 0 then 1 else -1 := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
    ext <;> simp [qb_zero, qb_one, qb_two, qb_three, pow_two]

lemma star_qb (i : Fin 4) : star (qb i) = if i = 0 then 1 else -qb i := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
    ext <;> simp [qb_zero, qb_one, qb_two, qb_three]

lemma qb_normSq (i : Fin 4) : Quaternion.normSq (qb i) = 1 :=
  (Quaternion.inner_self _).symm.trans (qb.inner_eq_one i)

lemma star_qb_mul_qb (i : Fin 4) : star (qb i) * qb i = 1 := by
  rw [Quaternion.star_mul_self, qb_normSq, Quaternion.coe_one]

lemma qb_mul_star_qb (i : Fin 4) : qb i * star (qb i) = 1 := by
  rw [Quaternion.self_mul_star, qb_normSq, Quaternion.coe_one]

lemma qb_mul_one_two : qb 1 * qb 2 = qb 3 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qb_mul_two_three : qb 2 * qb 3 = qb 1 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qb_mul_three_one : qb 3 * qb 1 = qb 2 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qb_mul_two_one : qb 2 * qb 1 = -qb 3 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qb_mul_three_two : qb 3 * qb 2 = -qb 1 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qb_mul_one_three : qb 1 * qb 3 = -qb 2 := by
  ext <;> simp [qb_one, qb_two, qb_three]

lemma qre_mul_comm (x y : ℍ) : (x * y).re = (y * x).re := by simp [mul_comm]

lemma qre_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Quaternion.re_add, ih, Finset.sum_insert hi]

lemma qinner_mul_left (x y z : ℍ) : ⟪x * y, z⟫ = ⟪y, star x * z⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star,
      mul_assoc, qre_mul_comm x, mul_assoc]

lemma qinner_mul_right (x y z : ℍ) : ⟪x * y, z⟫ = ⟪x, z * star y⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]

lemma qb_re_ext {x y : ℍ} (h : ∀ i, (qb i * x).re = (qb i * y).re) : x = y := by
  apply star_injective
  apply qb.repr.injective
  ext i
  simpa only [qb.repr_apply_apply, Quaternion.inner_def, star_star] using h i

end OAI.NumberTheory.BSD

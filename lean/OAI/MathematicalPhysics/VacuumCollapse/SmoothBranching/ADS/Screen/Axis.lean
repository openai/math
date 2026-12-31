module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Price estimate for the axis choice

The gauge at a centered regular filling determines an axis via the
angular connection. When nearly vertical, it gives a nearly identity
orthogonal transformation. Here we prove the price estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

open ZoomCalc Wave.Lab Matrix

variable [Zoom]

private theorem cross (x y : KV 3) : cross3 x y = x ⨯₃ y := by
  ext i
  fin_cases i <;> rfl

public theorem axis_skew (x y : KV 3) :
    skewAxle (cross3 x y) = vecMulVec y x - vecMulVec x y := by
  ext i j
  simp only [skewAxle, of_apply, cross, cross_cross_eq_smul_sub_smul, dotProduct_single,
    mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, vecMulVec_apply]
  rw [mul_comm, mul_comm (y j)]

private theorem price_skew {p : ℝ} {x : KV 3}
    (h : Price p (x 0)) (j : Price p (x 1)) :
    Price p (skewAxle (cross3 (Pi.single 2 1) x)) := by
  rw [axis_skew]
  intro i k
  rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_mul, mul_one, one_mul,
      sub_self, sub_zero, zero_sub]
  exacts [Price.zero, Price.zero, h, Price.zero, Price.zero, j, h.neg, j.neg, Price.zero]

public theorem price_orient {p : ℝ} (hp : 0 ≤ p) {x : KV 3}
    (h : Price p (x 0)) (j : Price p (x 1)) (ht : 0 ≤ x 2) :
    Price p (orient x - 1) := by
  have hb := price_skew h j
  have hc : Price 0 (1 + x 2)⁻¹ :=
    Price.one.of_le (inv_nonneg.mpr (add_nonneg zero_le_one ht))
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht))
  rw [orient, add_assoc, add_sub_cancel_left]
  exact hb.add <| (hc.smul (hb.matMul hb)).mono (by rw [zero_add]; exact le_add_of_nonneg_left hp)

private theorem third {A : KV 3} (ha : A 2 ≠ 0) :
    ((A 2)⁻¹ • A : KV 3) 2 = 1 :=
  inv_mul_cancel₀ ha

private theorem oriented {p : ℝ} (hp : 0 ≤ p) {x : KV 3} (ht : x 2 = 1)
    (h : Price p (x 0)) (j : Price p (x 1)) :
    Price p (orient (KSph.toSph x).1 - 1) := by
  have hb : 1 ≤ krad x := by simpa only [ht, abs_one] using abs_le_krad x 2
  have hn : Price 0 (krad x)⁻¹ :=
    Price.one.of_le (inv_nonneg.mpr (krad_nonneg _)) (inv_le_one_of_one_le₀ hb)
  rw [KSph.val_toSph (krad_pos_iff.mp (zero_lt_one.trans_le hb))]
  apply price_orient hp
  · exact (hn.mul h).mono (zero_add _).ge
  · exact (hn.mul j).mono (zero_add _).ge
  · exact mul_nonneg (inv_nonneg.mpr (krad_nonneg _)) (ht.symm ▸ zero_le_one)

public theorem price_getQ {p : ℝ} (hp : 0 ≤ p) {A : KV 3} (ha : A 2 ≠ 0)
    (h : Price p (A 0 / A 2)) (j : Price p (A 1 / A 2)) :
    Price p (getQ A - 1) := by
  apply oriented hp (third ha)
  · simpa only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using h
  · simpa only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using j

/-! Verify the orthogonal transformation using a pair of reflections. -/

private noncomputable def house (α : K) (v : KV 3) : KMat 3 3 :=
  1 - α • vecMulVec v v

private lemma house_orth {α : K} {v : KV 3} (h : α * (v ⬝ᵥ v) = 2) :
    (house α v)ᵀ * house α v = 1 := by
  unfold house
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, mul_sub, mul_one,
    sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    smul_smul α (v ⬝ᵥ v), h]
  rw [two_smul, smul_add]
  abel

private lemma house_det {α : K} {v : KV 3} (h : α * (v ⬝ᵥ v) = 2) :
    (house α v).det = -1 := by
  rw [house, sub_eq_add_neg, ← vecMulVec_smul, ← vecMulVec_neg, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, neg_dotProduct, smul_dotProduct, smul_eq_mul, h]
  norm_num

private lemma house_vec (α : K) (v x : KV 3) :
    house α v *ᵥ x = x - (α * (v ⬝ᵥ x)) • v := by
  rw [house, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

private lemma rotate {x y : KV 3} {β : K} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hb : β * (1 + x ⬝ᵥ y) = 1) :
    let b := vecMulVec y x - vecMulVec x y
    let U := 1 + b + β • (b * b)
    Uᵀ * U = 1 ∧ U.det = 1 ∧ U *ᵥ x = y := by
  intro b U
  have h₁ : β * ((x + y) ⬝ᵥ (x + y)) = 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hx, hy, dotProduct_comm y, mul_add,
      add_comm _ 1, hb, one_add_one_eq_two]
  have h₂ : 2 * (x ⬝ᵥ x) = 2 := by rw [hx, mul_one]
  have hr : β * ((x + y) ⬝ᵥ x) = 1 := by rw [add_dotProduct, hx, dotProduct_comm y, hb]
  have eqn : U = house β (x + y) * house 2 x := by
    symm
    rw [house, house, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_comm β, smul_smul β, hr]
    dsimp only [U, b]
    rw [add_vecMulVec, vecMulVec_add, vecMulVec_add, add_vecMulVec]
    simp only [sub_mul, mul_sub, vecMulVec_mul_vecMulVec, hx, hy, vecMulVec_smul,
      one_smul, dotProduct_comm y x]
    linear_combination (norm := module)
      -hb • (vecMulVec y x + vecMulVec x y)
  rw [eqn]
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ (house β _), house_orth h₁, one_mul,
      house_orth h₂]
  · rw [det_mul, house_det h₁, house_det h₂, neg_mul_neg, one_mul]
  · rw [← mulVec_mulVec, house_vec 2, h₂, two_smul,
      show x - (x + x) = -x by abel, mulVec_neg, house_vec, hr, one_smul]
    abel

public lemma orient_spec {y : KV 3} (hy : y ⬝ᵥ y = 1) (ht : 0 ≤ y 2) :
    (orient y)ᵀ * orient y = 1 ∧ (orient y).det = 1 ∧ (orient y).col 2 = y := by
  rw [← mulVec_single_one, orient, axis_skew]
  apply rotate _ hy
  · rw [single_dotProduct, one_mul]
    exact inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one ht).ne'
  · rw [single_dotProduct, Pi.single_eq_same, one_mul]

public lemma getQ_spec {A : KV 3} (ha : A 2 ≠ 0) :
    (getQ A)ᵀ * getQ A = 1 ∧ (getQ A).det = 1 ∧
    A = (A 2 * krad ((A 2)⁻¹ • A)) • (getQ A).col 2 := by
  let x : KV 3 := (A 2)⁻¹ • A
  let y := KSph.toSph x
  have ht : x 2 = 1 := third ha
  have hx : x ≠ 0 := fun h => zero_ne_one ((congrFun h.symm 2).trans ht)
  have hy : y.1 = (krad x)⁻¹ • x := KSph.val_toSph hx
  have h : 0 ≤ y.1 2 := by
    rw [hy, Pi.smul_apply, ht, smul_eq_mul, mul_one]
    exact inv_nonneg.mpr (krad_nonneg _)
  obtain ⟨h₁, h₂, h₃⟩ := orient_spec y.2 h
  refine ⟨h₁, h₂, ?_⟩
  change A = (A 2 * krad x) • (orient y.1).col 2
  rw [h₃, hy, mul_smul, smul_inv_smul₀ (krad_pos_iff.mpr hx).ne']
  exact (smul_inv_smul₀ ha A).symm

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

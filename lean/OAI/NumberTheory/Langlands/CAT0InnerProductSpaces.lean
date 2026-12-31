module

public import OAI.NumberTheory.Langlands.CAT0Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Real inner product spaces

They are CAT(0) cones, with the usual vector operations. Use
`letI := CAT0Cone.of_innerProductSpace E`. Global instances for ℝ.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hilbert_comp (x y : E) (t : ℝ) :
    IsComparisonPoint x y t ((1 - t) • x + t • y) := by
  intro z
  simp only [dist_eq_norm_sub, norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x y]
  exact le_of_eq (by ring)

private lemma hilbert_cat : CAT0 E where
  comparison x y t _ _ := ⟨_, hilbert_comp x y t⟩

lemma interp_eq_smul_add (x y : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp x y t = (1 - t) • x + t • y := by
  have : CAT0 E := hilbert_cat
  exact ((hilbert_comp x y t).eq ht ht').symm

private lemma hilbert_radial (x : E) {r : ℝ} (hr : 0 ≤ r) : IsRadialPoint x r (r • x) := by
  constructor
  · simp [norm_smul, abs_of_nonneg hr]
  rw [dist_eq_norm_sub, show r • x - x = (r - 1) • x by rw [sub_smul, one_smul], norm_smul]
  simp

variable (E) in
lemma CAT0Cone.of_innerProductSpace : CAT0Cone E where
  toCAT0 := hilbert_cat
  similar x y t ht ht' := by
    rw [interp_eq_smul_add _ _ ht ht', interp_eq_smul_add _ _ ht ht', smul_zero, zero_add,
      zero_add, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  radial x _ hr := ⟨_, hilbert_radial x hr⟩

lemma dilate_eq_smul (x : E) {r : ℝ} (hr : 0 ≤ r) : dilate r x = r • x := by
  have := CAT0Cone.of_innerProductSpace E
  exact ((hilbert_radial x hr).eq hr).symm

lemma coneAdd_eq_add (x y : E) : coneAdd x y = x + y := by
  rw [coneAdd, dilate_eq_smul _ zero_le_two,
    interp_eq_smul_add _ _ (by norm_num) (by norm_num), smul_add, smul_smul, smul_smul]
  norm_num

lemma pairing_eq_inner (x y : E) : pairing x y = inner ℝ x y := by
  rw [pairing, dist_zero_right, dist_zero_right, dist_eq_norm_sub, norm_sub_sq_real]
  ring

instance : CAT0Cone ℝ := CAT0Cone.of_innerProductSpace ℝ

lemma interp_real (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp x y t = (1 - t) * x + t * y :=
  interp_eq_smul_add x y ht ht'

lemma pairing_real (x y : ℝ) : pairing x y = x * y := by
  simp [pairing_eq_inner, mul_comm]

end OAI.NumberTheory.Langlands

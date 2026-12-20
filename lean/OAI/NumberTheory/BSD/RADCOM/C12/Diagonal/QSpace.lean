module
public import Mathlib.Analysis.Quaternion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion RealInnerProductSpace

/-- Left quaternionic space. -/
structure QSpace where
  carrier : Type 1
  [add : NormedAddCommGroup carrier]
  [ips : InnerProductSpace ℝ carrier]
  [action : Module ℍ carrier]
  [tower : IsScalarTower ℝ ℍ carrier]
  H : carrier → carrier → ℍ
  H_star (x y) : star (H x y) = H y x
  H_add (x y z) : H (x + y) z = H x z + H y z
  H_smul (q : ℍ) (x y) : H (q • x) y = q * H x y
  H_re (x y) : (H x y).re = ⟪x, y⟫

attribute [instance] QSpace.add QSpace.ips QSpace.action QSpace.tower
instance : CoeSort QSpace (Type 1) := ⟨QSpace.carrier⟩

namespace QSpace

variable (L : QSpace)

attribute [simp] H_add H_smul H_re H_star

lemma coe_smul (r : ℝ) (x : L) : (r : ℍ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℍ r x

@[simp] lemma H_real_smul (r : ℝ) (x y : L) : L.H (r • x) y = r • L.H x y := by
  rw [← L.coe_smul, H_smul, Quaternion.coe_mul_eq_smul]

@[simp] lemma H_smul_right (q : ℍ) (x y : L) : L.H x (q • y) = L.H x y * star q := by
  rw [← L.H_star _ x, H_smul, star_mul, H_star]

@[simp] lemma H_real_smul_right (r : ℝ) (x y : L) : L.H x (r • y) = r • L.H x y := by
  rw [← L.coe_smul, H_smul_right, Quaternion.star_coe, Quaternion.mul_coe_eq_smul]

@[simp] lemma H_add_right (x y z : L) : L.H x (y + z) = L.H x y + L.H x z := by
  rw [← L.H_star _ x, H_add, star_add, H_star, H_star]

/-- Left linearity. -/
def left (y : L) : L →ₗ[ℍ] ℍ where
  toFun x := L.H x y
  map_add' _ _ := H_add ..
  map_smul' _ _ := H_smul ..

/-- Real bilinear version. -/
def bil : L →ₗ[ℝ] L →ₗ[ℝ] ℍ where
  toFun x := {
    toFun := L.H x
    map_add' := L.H_add_right x
    map_smul' := fun _ _ ↦ H_real_smul_right ..
  }
  map_add' _ _ := LinearMap.ext fun _ ↦ H_add ..
  map_smul' _ _ := LinearMap.ext fun _ ↦ H_real_smul ..

@[simp] lemma left_apply (x y : L) : L.left y x = L.H x y := rfl
@[simp] lemma bil_apply (x y : L) : L.bil x y = L.H x y := rfl

@[simp] lemma H_zero (y : L) : L.H 0 y = 0 := map_zero (L.left y)
@[simp] lemma H_zero_right (x : L) : L.H x 0 = 0 := map_zero (L.bil x)
@[simp] lemma H_neg (x y : L) : L.H (-x) y = -L.H x y := map_neg (L.left y) x
@[simp] lemma H_neg_right (x y : L) : L.H x (-y) = -L.H x y := map_neg (L.bil x) y
@[simp] lemma H_sub (x y z : L) : L.H (x - y) z = L.H x z - L.H y z := map_sub (L.left z) x y
@[simp] lemma H_sub_right (x y z : L) : L.H x (y - z) = L.H x y - L.H x z :=
  map_sub (L.bil x) y z

lemma H_sum {ι : Type*} (s : Finset ι) (f : ι → L) (y : L) :
    L.H (∑ i ∈ s, f i) y = ∑ i ∈ s, L.H (f i) y := map_sum (L.left y) f s

lemma H_sum_right {ι : Type*} (x : L) (s : Finset ι) (f : ι → L) :
    L.H x (∑ i ∈ s, f i) = ∑ i ∈ s, L.H x (f i) := map_sum (L.bil x) f s

lemma H_self (x : L) : L.H x x = (↑(‖x‖ ^ 2) : ℍ) := by
  rw [Quaternion.star_eq_self.mp (L.H_star x x), H_re, real_inner_self_eq_norm_sq]

lemma H_self_eq_zero (x : L) : L.H x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ inner_self_eq_zero.mp <| (L.H_re ..).symm.trans (congrArg _ h), by rintro rfl; simp⟩

lemma norm_smul (q : ℍ) (x : L) : ‖q • x‖ = ‖q‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, ← L.H_re, H_smul, H_smul_right, H_self,
    Quaternion.coe_mul_eq_smul, mul_smul_comm, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self]
  simp only [Quaternion.re_smul, smul_eq_mul, Quaternion.re_coe]; ring

end QSpace
end OAI.NumberTheory.BSD.RADCOM

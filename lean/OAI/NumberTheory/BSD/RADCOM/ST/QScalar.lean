module
public import Mathlib.Analysis.Quaternion

/-!
# Quaternionic coordinates
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

open scoped RealInnerProductSpace

instance : CharZero ℍ := ⟨fun _ _ h => Nat.cast_injective (R := ℝ)
  (congrArg (fun q : ℍ => q.re) h)⟩

def qi : ℍ := ⟨0, 1, 0, 0⟩
def qj : ℍ := ⟨0, 0, 1, 0⟩
def qk : ℍ := ⟨0, 0, 0, 1⟩

@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl
@[simp] lemma qk_re : qk.re = 0 := rfl
@[simp] lemma qk_imI : qk.imI = 0 := rfl
@[simp] lemma qk_imJ : qk.imJ = 0 := rfl
@[simp] lemma qk_imK : qk.imK = 1 := rfl

@[simp] lemma qi_mul_qi : qi * qi = -1 := by ext <;> simp
@[simp] lemma qi_mul_qj : qi * qj = qk := by ext <;> simp
@[simp] lemma qi_mul_qk : qi * qk = -qj := by ext <;> simp
@[simp] lemma qj_mul_qi : qj * qi = -qk := by ext <;> simp
@[simp] lemma qj_mul_qj : qj * qj = -1 := by ext <;> simp
@[simp] lemma qj_mul_qk : qj * qk = qi := by ext <;> simp
@[simp] lemma qk_mul_qi : qk * qi = qj := by ext <;> simp
@[simp] lemma qk_mul_qj : qk * qj = -qi := by ext <;> simp
@[simp] lemma qk_mul_qk : qk * qk = -1 := by ext <;> simp

@[simp] lemma star_qi : star qi = -qi := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qi : Quaternion.normSq qi = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qi : ‖qi‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qi : qi⁻¹ = -qi := by simp [Quaternion.inv_def]

@[simp] lemma star_qj : star qj = -qj := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qj : Quaternion.normSq qj = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qj : ‖qj‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qj : qj⁻¹ = -qj := by simp [Quaternion.inv_def]

@[simp] lemma star_qk : star qk = -qk := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qk : Quaternion.normSq qk = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qk : ‖qk‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qk : qk⁻¹ = -qk := by simp [Quaternion.inv_def]

/-- Standard orthonormal basis $(1, i, j, k)$. -/
def qb : OrthonormalBasis (Fin 4) ℝ ℍ :=
  .ofRepr Quaternion.linearIsometryEquivTuple

@[simp] lemma qb_zero : qb 0 = 1 := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_one : qb 1 = qi := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_two : qb 2 = qj := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_three : qb 3 = qk := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl

lemma re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

lemma real_inner_quat_def' (p q : ℍ) : ⟪p, q⟫ = (star p * q).re :=
  (real_inner_comm q p).trans (re_mul_comm q (star p))

lemma qRe_inner (p : ℍ) : ⟪p, (1 : ℍ)⟫ = p.re := by simp [Quaternion.inner_def]

lemma qRe_le (p : ℍ) : |p.re| ≤ ‖p‖ := by
  simpa [qRe_inner] using abs_real_inner_le_norm p 1

@[simp, norm_cast] lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) :=
  map_neg Quaternion.ofComplex _

@[simp, norm_cast] lemma coeComplex_star (z : ℂ) :
    ((starRingEnd ℂ z : ℂ) : ℍ) = star (z : ℍ) := by ext <;> simp

@[simp] lemma normSq_coeComplex (z : ℂ) :
    Quaternion.normSq (z : ℍ) = Complex.normSq z := by
  simp [Quaternion.normSq_def, Complex.normSq_apply]

@[simp, norm_cast] lemma norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_coeComplex,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

@[fun_prop] lemma continuous_coeComplex : Continuous Quaternion.coeComplex :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

@[simp, norm_cast] lemma coeComplex_sub (z w : ℂ) :
    ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := map_sub Quaternion.ofComplex _ _

@[simp, norm_cast] lemma coeComplex_inv (z : ℂ) : ((z⁻¹ : ℂ) : ℍ) = (z : ℍ)⁻¹ :=
  map_inv₀ Quaternion.ofComplex _

@[simp, norm_cast] lemma coeComplex_div (z w : ℂ) :
    ((z / w : ℂ) : ℍ) = (z : ℍ) / (w : ℍ) := map_div₀ Quaternion.ofComplex _ _

lemma coeComplex_I : (Complex.I : ℍ) = qi := rfl

lemma qi_mul_complex (z : ℂ) : qi * (z : ℍ) = (z : ℍ) * qi := by ext <;> simp

lemma qj_mul_complex (z : ℂ) : qj * (z : ℍ) = star (z : ℍ) * qj := by ext <;> simp

@[simp, norm_cast] lemma qcoe_ratCast (x : ℚ) : ((x : ℝ) : ℍ) = (x : ℍ) :=
  map_ratCast (algebraMap ℝ ℍ) _

@[simp] lemma qre_ratCast (x : ℚ) : (x : ℍ).re = (x : ℝ) :=
  congrArg (fun q : ℍ => q.re) (qcoe_ratCast x).symm

@[simp] lemma qimI_ratCast (x : ℚ) : (x : ℍ).imI = 0 :=
  congrArg (fun q : ℍ => q.imI) (qcoe_ratCast x).symm

@[simp] lemma qimJ_ratCast (x : ℚ) : (x : ℍ).imJ = 0 :=
  congrArg (fun q : ℍ => q.imJ) (qcoe_ratCast x).symm

@[simp] lemma qimK_ratCast (x : ℚ) : (x : ℍ).imK = 0 :=
  congrArg (fun q : ℍ => q.imK) (qcoe_ratCast x).symm

lemma re_conj {u : ℍ} (hu : u ≠ 0) (x : ℍ) : (u * x * u⁻¹).re = x.re := by
  rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

lemma qi_mul_comm_iff (x : ℍ) : qi * x = x * qi ↔ x.imJ = 0 ∧ x.imK = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun q : ℍ => q.imJ) h
    have h₂ := congrArg (fun q : ℍ => q.imK) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    ext <;> simp [h₁, h₂]

lemma qi_mul_anticomm_iff (x : ℍ) : qi * x = -(x * qi) ↔ x.re = 0 ∧ x.imI = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun q : ℍ => q.re) h
    have h₂ := congrArg (fun q : ℍ => q.imI) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    ext <;> simp [h₁, h₂]

end OAI.NumberTheory.BSD.RADCOM

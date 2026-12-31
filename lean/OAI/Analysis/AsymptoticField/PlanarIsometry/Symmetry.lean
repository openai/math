module

public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Piola
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Length
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Matrix and reflection tests

Matrix formulas and reflection tests for the horizontal action.
In particular, every point has a reflection through it. A pseudovector
field (transforming with an extra determinant sign) must therefore be
angular. We also work out covariance of derivatives and divergence-free
identities.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace PlanarIsometry.O2

open Set
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Matrix formulas -/

section Matrix

def mat (g : O2) : AsymptoticMatrix3 :=
  !![g.cos, -g.sin*g.sign, 0;
     g.sin,  g.cos*g.sign, 0;
     0,      0,            1]

variable (g h : O2)

theorem mulVec_mat (x : AsymptoticVector3) : g.mat *ᵥ x = g.act x := by
  ext i; fin_cases i
  all_goals
    simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      act_apply, act2_zero, act2_one, sub_eq_add_neg]

theorem det_mat : g.mat.det = g.sign := by
  simp [mat, Matrix.det_fin_three]
  linear_combination g.sign * g.sin_sq_add_cos_sq

theorem jacobianWithin_act (x : AsymptoticVector3) : jacobianWithin univ g.act x = g.mat :=
  Matrix.ext_of_mulVec_single fun _ => by rw [jacobianWithin_mulVec, dirDerivWithin_act, mulVec_mat]

theorem mat_mul : (g * h).mat = g.mat * h.mat :=
  Matrix.ext_of_mulVec_single fun _ => by
    rw [← Matrix.mulVec_mulVec, mulVec_mat, mulVec_mat, mulVec_mat, mul_act]

@[simp] theorem mat_one : (1 : O2).mat = 1 :=
  Matrix.ext_of_mulVec_single fun _ => by rw [mulVec_mat, one_act, Matrix.one_mulVec]

theorem transpose_mat : g.matᵀ = (g⁻¹).mat := by
  refine Matrix.ext_of_mulVec_single fun _ => dotProduct_eq_iff.mp fun _ => ?_
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
    mulVec_mat, mulVec_mat, act_dotProduct, inv_inv]

theorem transpose_mat_mul : g.matᵀ * g.mat = 1 := by rw [transpose_mat, ← mat_mul]; simp

theorem mat_mul_transpose : g.mat * g.matᵀ = 1 := by rw [transpose_mat, ← mat_mul]; simp

theorem inv_mat : g.mat⁻¹ = g.matᵀ := Matrix.inv_eq_right_inv g.mat_mul_transpose

theorem adjugate_mat : g.mat.adjugate = g.sign • g.matᵀ := by
  calc
    _ = g.mat.adjugate * (g.mat * g.matᵀ) := by rw [mat_mul_transpose, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      det_mat, one_mul]

theorem adj_transpose_mat : g.matᵀ.adjugate = g.sign • g.mat := by
  rw [← Matrix.adjugate_transpose, adjugate_mat, Matrix.transpose_smul,
    Matrix.transpose_transpose]

theorem ni_mat : NearlyInternal mat := by
  refine NearlyInternalOn.of_entry fun i j => ?_
  change NearlyInternalOn (fun g : O2 => (mat g).col j i) _
  simp_rw [← Matrix.mulVec_single_one, mulVec_mat]
  exact (NearlyInternalOn.actO2 NearlyInternalOn.id (NearlyInternalOn.const _)).apply _

end Matrix

/-! ## Rotation and reflection tests -/

section Rotation

@[simp] theorem clen_act2 (g : O2) (x : AsymptoticVector2) : clen (g.act2 x) = clen x := by
  rw [clen, dotProduct_act2]; rfl

@[simp] theorem clen_act (g : O2) (x : AsymptoticVector3) : clen (g.act x) = clen x := by
  rw [clen, dotProduct_act]; rfl

private theorem sqsum (x : AsymptoticVector2) : clen x ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [sq_clen, dotProduct, Fin.sum_univ_two, sq, sq]

/-- Rotate until the first coordinate matches; then use either this
angle or its negative. -/
theorem polar (x : AsymptoticVector2) : ∃ t : 𝓡, rotate2 t ![clen x, 0] = x := by
  let y : AsymptoticVector2 := ![clen x, 0]
  have hle := abs_le.mp (abs_le_clen x 0)
  have hNI : NearlyInternalOn (fun t => rotate2 t y 0) (uIcc (1/2) 0) := by fun_prop
  obtain ⟨t, _, e, _⟩ := hNI.hit (c := x 0)
    (by rw [rotate2, half_act2]; exact hle.left)
    (by rw [rotate2, proper_zero, one_act2]; exact hle.right)
  have sqe : (rotate2 t y 1)^2 = (x 1)^2 := by
    apply add_left_cancel (a := (x 0)^2)
    calc
      _ = clen (rotate2 t y)^2 := by rw [sqsum, e]
      _ = clen x ^ 2 := by rw [clen_act2, sqsum]; simp [y]
      _ = _ := sqsum x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqe with h | h
  · exact ⟨t, funext fun i => by fin_cases i <;> [exact e; exact h]⟩
  · refine ⟨-t, ?_⟩
    ext i; fin_cases i
    · simpa [act2_zero, proper_neg, y] using e
    · simpa [act2_one, proper_neg, y] using congrArg Neg.neg h

theorem rotate2_to {x y : AsymptoticVector2} (h : clen x = clen y) : ∃ t : 𝓡, rotate2 t x = y := by
  obtain ⟨a, ha⟩ := polar x
  obtain ⟨b, hb⟩ := polar y
  rw [h] at ha
  refine ⟨b + -a, ?_⟩
  rw [← ha, rotate2, proper_add, proper_neg, mul_act2, inv_act2_cancel, hb]

theorem rotate_to {x y : AsymptoticVector3} (h : clen (hor x) = clen (hor y)) (z : x 2 = y 2) :
    ∃ t : 𝓡, rotate t x = y := by
  obtain ⟨t, e⟩ := rotate2_to h
  exact ⟨t, ext_hor (by simpa using e) z⟩

end Rotation

section Reflection

def mirror : O2 := ⟨0, true⟩

@[simp] theorem sign_mirror : mirror.sign = -1 := rfl

@[simp] theorem mirror_apply (x : AsymptoticVector2) : mirror.act2 x = ![x 0, -x 1] := by
  ext i; fin_cases i <;> simp [act2_zero, act2_one, mirror, cos, sin, sign]

theorem exists_reflection2 (x : AsymptoticVector2) : ∃ g : O2, g.sign = -1 ∧ g.act2 x = x := by
  obtain ⟨t, e⟩ := polar x
  refine ⟨proper t * (mirror * (proper t)⁻¹), by simp, ?_⟩
  rw [← e, mul_act2, mul_act2, inv_act2_cancel]; simp

theorem exists_reflection (x : AsymptoticVector3) : ∃ g : O2, g.sign = -1 ∧ g.act x = x := by
  obtain ⟨g, s, e⟩ := exists_reflection2 (hor x)
  exact ⟨g, s, ext_hor (by rw [hor_act, e]) rfl⟩

-- Rotate to the standard mirror.
theorem radial {x v : AsymptoticVector2} (h : ∀ g : O2, g.act2 x = x → g.act2 v = v) :
    ∃ a : 𝓡, v = a • x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by rw [smul_zero]; exact eq_zero_of_invariant v (fun _ => h _ (map_zero _))⟩
  obtain ⟨t, e⟩ := polar x
  let p := proper t
  have he : p⁻¹.act2 x = ![clen x, 0] :=
    p.injective_act2 ((act2_inv_cancel p x).trans e.symm)
  let w := p⁻¹.act2 v
  have hm : mirror.act2 w = w := by
    apply p.injective_act2
    change p.act2 (mirror.act2 (p⁻¹.act2 v)) = p.act2 (p⁻¹.act2 v)
    rw [act2_inv_cancel, ← mul_act2, ← mul_act2]
    apply h
    rw [mul_act2, mul_act2, he, mirror_apply]
    simpa using e
  have hz : w 1 = 0 := by
    apply neg_eq_self.mp
    simpa using congrFun hm 1
  refine ⟨w 0 / clen x, ?_⟩
  apply p⁻¹.injective_act2
  rw [map_smul, he]
  change w = _
  ext i; fin_cases i
  · exact (div_mul_cancel₀ _ (clen_eq_zero.not.mpr hx)).symm
  · simp [hz]

theorem axial_of_signed {x v : AsymptoticVector3}
    (h : ∀ g : O2, g.act x = x → g.sign • g.act v = v) : v 2 = 0 := by
  obtain ⟨g, s, e⟩ := exists_reflection x
  apply neg_eq_self.mp
  simpa [s] using congrFun (h g e) 2

theorem radial_of_unsigned {x v : AsymptoticVector3} (h : ∀ g : O2, g.act x = x → g.act v = v) :
    ∃ a : 𝓡, hor v = a • hor x :=
  radial fun g hg => by
    rw [← hor_act, h g (ext_hor (by rw [hor_act, hg]) rfl)]

/-- Spin turns a pseudovector into an ordinary vector. -/
theorem angular {x v : AsymptoticVector3} (h : ∀ g : O2, g.act x = x → g.sign • g.act v = v) :
    ∃ a : 𝓡, v = a • spin x := by
  have hs (g : O2) (hg : g.act x = x) : g.act (spin v) = spin v := by
    nth_rw 2 [← h g hg]
    rw [map_smul, spin_act, sign_smul_sign]
  obtain ⟨a, e⟩ := radial_of_unsigned hs
  rw [hor_spin] at e
  refine ⟨-a, ext_hor ?_ (by simp [axial_of_signed h])⟩
  rw [map_smul, hor_spin, neg_smul, ← map_smul, ← e, spin2_spin2, neg_neg]

end Reflection

/-! ## Pseudovectors as spin with symmetric speed -/

section

/-- Read the spin coefficient, using the Euclidean inner product. -/
def readSpin (w : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : 𝓡 :=
  (w x ⬝ᵥ spin x) / (spin x ⬝ᵥ spin x)

variable {w : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
variable (h : ∀ g : O2, w (g.act x) = g.sign • g.act (w x))
include h

theorem reconstruct : readSpin w x • spin x = w x := by
  obtain ⟨a, e⟩ := angular (x := x) (v := w x) fun g eg => by rw [← h g, eg]
  rw [readSpin, e, smul_dotProduct, smul_eq_mul]
  by_cases hz : spin x = 0
  · simp [hz]
  · rw [mul_div_cancel_right₀ _ (dotProduct_self_eq_zero.not.mpr hz)]

theorem read_act (g : O2) : readSpin w (g.act x) = readSpin w x := by
  simp only [readSpin, h, spin_act, smul_dotProduct, dotProduct_smul, dotProduct_act,
    sign_smul_sign]

end

/-! ## Covariance

The derivative identities here work even for arbitrary functions. -/

open Filter
open scoped Topology FastCol

variable (g : O2) {x : AsymptoticVector3}

private def equ : AsymptoticVector3 ≃L[𝓡] AsymptoticVector3 :=
  .equivOfInverse' g.act g⁻¹.act
    (ContinuousLinearMap.ext (g.act_inv_cancel))
    (ContinuousLinearMap.ext (g.inv_act_cancel))

lemma dirDerivWithin_cov_scalar {f h : AsymptoticVector3 → 𝓡}
    (e : ∀ᶠ y in 𝓝 x, h (g.act y) = f y) (v) :
    dirDerivWithin univ (g.act v) h (g.act x) = dirDerivWithin univ v f x := by
  have ee : h ∘ equ g =ᶠ[𝓝 x] f := e
  have d := ee.fderiv_eq (𝕜 := 𝓡)
  rw [ContinuousLinearEquiv.comp_right_fderiv] at d
  simp only [dirDerivWithin, fderivWithin_univ]
  exact DFunLike.congr_fun d v

variable {f h : AsymptoticVector3 → AsymptoticVector3}

lemma dirDerivWithin_cov_smul (a : 𝓡) (e : ∀ᶠ y in 𝓝 x, h (g.act y) = a • g.act (f y)) (v) :
    dirDerivWithin univ (g.act v) h (g.act x) = a • g.act (dirDerivWithin univ v f x) := by
  have ee : h ∘ equ g =ᶠ[𝓝 x] a • (equ g ∘ f) := e
  have d := ee.fderiv_eq (𝕜 := 𝓡)
  rw [ContinuousLinearEquiv.comp_right_fderiv, fderiv_const_smul_field, Pi.smul_apply,
    ContinuousLinearEquiv.comp_fderiv] at d
  simp only [dirDerivWithin, fderivWithin_univ]
  exact DFunLike.congr_fun d v

lemma dirDerivWithin_cov (e : ∀ᶠ y in 𝓝 x, h (g.act y) = g.act (f y)) (v) :
    dirDerivWithin univ (g.act v) h (g.act x) = g.act (dirDerivWithin univ v f x) := by
  rw [dirDerivWithin_cov_smul g 1 (by simpa using e), one_smul]

def conjugate (A : AsymptoticMatrix3) : AsymptoticMatrix3 := g.mat * A * g.matᵀ

lemma conjugate_mulVec (A : AsymptoticMatrix3) (v) :
    conjugate g A *ᵥ g.act v = g.act (A *ᵥ v) := by
  rw [conjugate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, O2.transpose_mat,
    O2.mulVec_mat, O2.mulVec_mat, O2.inv_act_cancel]

lemma jacobianWithin_cov_smul (a : 𝓡) (e : ∀ᶠ y in 𝓝 x, h (g.act y) = a • g.act (f y)) :
    jacobianWithin univ h (g.act x) = a • conjugate g (jacobianWithin univ f x) := by
  suffices ∀ v, jacobianWithin univ h (g.act x) *ᵥ v =
    (a • conjugate g (jacobianWithin univ f x)) *ᵥ v from
    Matrix.ext_of_mulVec_single (fun _ => this _)
  intro v
  obtain ⟨w, rfl⟩ := g.surjective_act v
  rw [jacobianWithin_mulVec, dirDerivWithin_cov_smul g a e,
    Matrix.smul_mulVec, conjugate_mulVec, jacobianWithin_mulVec]

lemma jacobianWithin_cov (e : ∀ᶠ y in 𝓝 x, h (g.act y) = g.act (f y)) :
    jacobianWithin univ h (g.act x) = conjugate g (jacobianWithin univ f x) := by
  rw [jacobianWithin_cov_smul g 1 (by simpa using e), one_smul]

variable (A : AsymptoticMatrix3)

lemma conjugate_transpose : (conjugate g A)ᵀ = conjugate g Aᵀ := by
  simp [conjugate, Matrix.mul_assoc]

lemma conjugate_inv : (conjugate g A)⁻¹ = conjugate g A⁻¹ := by
  rw [conjugate, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    O2.inv_mat, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  rfl

lemma conjugate_det : (conjugate g A).det = A.det := by
  rw [conjugate, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
      O2.det_mat, O2.sign_mul_sign, one_mul]

lemma conjugate_trace : (conjugate g A).trace = A.trace := by
  rw [conjugate, Matrix.trace_mul_cycle, O2.transpose_mat_mul, one_mul]

lemma conjugate_adjugate : (conjugate g A).adjugate = conjugate g A.adjugate := by
  simp only [conjugate, Matrix.adjugate_mul_distrib, adj_transpose_mat, adjugate_mat,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, sign_smul_sign]

lemma conjugate_axial :
    AsymptoticField.axial (conjugate g A) = g.sign • g.act (AsymptoticField.axial A) := by
  simpa only [conjugate, Matrix.transpose_transpose, adj_transpose_mat, Matrix.smul_mulVec,
    mulVec_mat] using axial_pull g.matᵀ A

lemma cross_cov (u v : AsymptoticVector3) :
    g.act u ⨯₃ (g.sign • g.act v) = g.act (u ⨯₃ v) := by
  rw [map_smul, ← mulVec_mat g u, ← mulVec_mat g v, cross_mulVec,
    adj_transpose_mat, Matrix.smul_mulVec, sign_smul_sign, mulVec_mat]

lemma cdiv_cov (e : ∀ᶠ y in 𝓝 x, h (g.act y) = g.sign • g.act (f y)) :
    cdiv univ h (g.act x) = g.sign * cdiv univ f x := by
  rw [← trace_jacobianWithin, ← trace_jacobianWithin,
    jacobianWithin_cov_smul g _ e, Matrix.trace_smul, smul_eq_mul,
    conjugate_trace]

lemma ccurl_cov (e : ∀ᶠ y in 𝓝 x, h (g.act y) = g.act (f y)) :
    ccurl univ h (g.act x) = g.sign • g.act (ccurl univ f x) := by
  rw [ccurl_eq_axial, ccurl_eq_axial, jacobianWithin_cov g e, conjugate_axial]

/-- A pseudo-vector with this symmetry has zero divergence: at any given
point reflect in a plane containing the axis and the point. -/
lemma cdiv_pseudo (e : ∀ (g : O2) y, f (g.act y) = g.sign • g.act (f y)) (x) :
    cdiv univ f x = 0 := by
  obtain ⟨g, hg, hx⟩ := exists_reflection x
  have h := cdiv_cov (x := x) g (Eventually.of_forall (e g))
  rw [hx, hg, neg_one_mul] at h
  exact eq_zero_of_neg_eq h.symm

lemma cdiv_smul_spin {b : AsymptoticVector3 → 𝓡}
    (e : ∀ (g : O2) y, b (g.act y) = b y) (x) :
    cdiv univ (fun y => b y • spin y) x = 0 := by
  apply cdiv_pseudo _ x
  intro g y
  rw [e, spin_act, map_smul, smul_comm]

end PlanarIsometry.O2

end

end OAI.Analysis.AsymptoticField

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Plane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc.PlaneWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Encoded plane stress calculation

Second-order spatial stress of deck profile, in cofactor variables (Rh2).
Completes the contract `Plane.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open CEFE CEFE.Wave

open Constraint

/-! ## Passing to physical data

First simplify `lower` on a single-phase jet.
-/

section
variable {h : Mat 3 3}

lemma d_toH (hd : h.det ≠ 0) (a : Mat 3 3) :
    fderiv ℝ toH h a = (-h.det) • toK h a := by
  unfold toH
  rw [fderiv_fun_smul (differentiable_det h) (differentiableAt_matrix_inv hd),
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    fderiv_det_apply_of_ne_zero hd, fderiv_matrix_inv hd, toK]
  rw [smul_neg, neg_smul, smul_sub, neg_sub, mul_smul, sub_eq_neg_add]

lemma d_fromH_toH (hd : 0 < h.det) (a : Mat 3 3) :
    fderiv ℝ fromH (toH h) (fderiv ℝ toH h a) = a := by
  have d : (toH h).det ≠ 0 := by
    rw [Change.det_toH hd]
    exact pow_ne_zero _ hd.ne'
  have p : DifferentiableAt ℝ toH h :=
    (differentiable_det h).smul (differentiableAt_matrix_inv hd.ne')
  have q : DifferentiableAt ℝ fromH (toH h) :=
    ((differentiable_det _).sqrt d).smul (differentiableAt_matrix_inv d)
  have e : fromH ∘ toH =ᶠ[𝓝 h] id := by
    filter_upwards [(differentiable_det h).continuousAt.eventually (lt_mem_nhds hd)] with x hx
    exact Change.fromH_toH hx
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp h q p, e.fderiv_eq, fderiv_id]
  rfl

abbrev Conn := Fin 3 → Fin 3 → Fin 3 → ℝ

lemma lower_plane (hd : 0 < h.det) (η : V 3) (a b : Mat 3 3) :
    Change.lower 0 ((toH h, toK h b), long3 η (fderiv ℝ toH h a)) =
      let Γ := Change.gamma h (long3 η a)
      (Change.lowScalar (toH h) (long3 η ((-h.det) • toK h a)) Γ +
        Change.extrinsic 0 h b,
       Change.lowMom (toK h b) Γ) := by
  have e : (fun i => fderiv ℝ fromH (toH h) (long3 η (fderiv ℝ toH h a) i)) =
      long3 η a := by
    funext i
    rw [long3, map_smul, d_fromH_toH hd]
    rfl
  simp only [Change.lower, dec, Change.fromH_toH hd, Change.fromK_toK hd, e]
  rw [d_toH hd.ne']

end

/-! ## Internal frame

Pull back the stress expressions. Write `up r` for contravariant pull to
coordinates (`r` is inverse frame).
-/

def up (r A : Mat 3 3) := r * A * rᵀ

def adjust (a : Mat 3 3) := a - a.trace • (1 : Mat 3 3)

def pullGamma (c r : Mat 3 3) (Γ : Conn) : Conn :=
  fun k i j => ∑ p, ∑ d, ∑ e, r k p * c d i * c e j * Γ p d e

def extQ (a : Mat 3 3) := (a * a).trace - a.trace ^ 2

section
variable {c r h : Mat 3 3} (hcr : c * r = 1) (hi : h⁻¹ = r * rᵀ)
include hcr

lemma up_vec (A : Mat 3 3) (x : V 3) :
    up r A *ᵥ (cᵀ *ᵥ x) = r *ᵥ (A *ᵥ x) := by
  rw [up, ← mulVec_mulVec, mulVec_mulVec x, ← transpose_mul, hcr, transpose_one,
    one_mulVec, mulVec_mulVec]

lemma bil_up (A : Mat 3 3) (x y : V 3) :
    bil (up r A) (cᵀ *ᵥ x) (cᵀ *ᵥ y) = bil A x y := by
  rw [bil, bil, up_vec hcr, mulVec_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, hcr, one_mulVec]

lemma lowMom_pull (A : Mat 3 3) (Γ : Conn) :
    Change.lowMom (up r A) (pullGamma c r Γ) = r *ᵥ Change.lowMom A Γ := by
  funext i
  simp only [mulVec, dotProduct, Change.lowMom, up, mul_apply, transpose_apply, pullGamma]
  tensor_ring [Shape.mul_kr hcr]

include hi

lemma inv_vec (x : V 3) : h⁻¹ *ᵥ (cᵀ *ᵥ x) = r *ᵥ x := by
  rw [hi, ← mulVec_mulVec, mulVec_mulVec x, ← transpose_mul, hcr, transpose_one, one_mulVec]

lemma inv_pull (a : Mat 3 3) :
    h⁻¹ * pull a c = r * a * c := by
  rw [hi, pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc r,
    ← transpose_mul, hcr, transpose_one, Matrix.mul_one]

lemma trace_conj (a : Mat 3 3) :
    (h⁻¹ * pull a c).trace = a.trace := by
  rw [inv_pull hcr hi, trace_mul_comm, ← Matrix.mul_assoc, hcr, Matrix.one_mul]

lemma toK_pull (a : Mat 3 3) :
    toK h (pull a c) = up r (adjust a) := by
  rw [toK, trace_conj hcr hi, inv_pull hcr hi, hi,
    Matrix.mul_assoc _ c, ← Matrix.mul_assoc c, hcr, Matrix.one_mul,
    up, adjust, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

lemma extrinsic_pull (b : Mat 3 3) :
    Change.extrinsic 0 h (pull b c) = h.det * extQ b := by
  simp only [Change.extrinsic, mul_zero, add_zero, trace_conj hcr hi, extQ]
  rw [inv_pull hcr hi, ← Matrix.mul_assoc _ _ c, trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [hcr, Matrix.one_mul, Matrix.mul_assoc b c r, hcr, Matrix.mul_one]

lemma lowScalar_pull (A : Mat 3 3) (Γ : Conn) (x : V 3) :
    Change.lowScalar (toH h) (long3 (cᵀ *ᵥ x) ((-h.det) • up r A)) (pullGamma c r Γ) =
      h.det * Change.lowScalar 1 (long3 x (-A)) Γ := by
  simp only [Change.lowScalar, long3, toH, hi, up, mul_apply, Matrix.smul_apply,
    Matrix.neg_apply, one_apply, mulVec, dotProduct, transpose_apply, pullGamma]
  tensor_ring [Shape.mul_kr hcr]

end

/-! ## Flat calculation

Everything now reduces using the transverse-tracefree identities.
-/

namespace Shape

variable (s : Shape)

/-- Squared cosection size (shape strength). -/
def amp := (∑ i, ∑ j, s.w i j * s.w i j) / 4

def x := s.t • s.n

variable (hs : s.TT)
include hs

lemma principal_a : bil (adjust s.a) s.x s.x = 0 := by
  simp only [bil, mulVec, dotProduct, adjust, a, x,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.trace, diag_apply, one_apply, Pi.smul_apply,
    of_apply]
  tensor_ring [hs.unit, hs.trans, hs.tr]

lemma principal_b : adjust s.b *ᵥ s.x = 0 := by
  funext i
  simp only [mulVec, dotProduct, adjust, b, x,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.trace, diag_apply, one_apply, Pi.smul_apply,
    of_apply, Pi.zero_apply]
  tensor_ring [hs.symm, hs.unit, hs.trans, hs.tr]

lemma flat_ext : extQ s.b = s.amp * s.t ^ 2 := by
  simp only [extQ, b, Matrix.trace, diag_apply, mul_apply, of_apply, amp]
  tensor_ring [hs.symm, hs.unit, hs.trans, hs.tr]

lemma flat_mom :
    Change.lowMom (adjust s.b) s.gamma = (-s.amp * s.t) • s.x := by
  funext i
  simp only [Change.lowMom, gamma, adjust, b,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.trace, diag_apply, one_apply, of_apply,
    amp, x, Pi.smul_apply]
  tensor_ring [hs.symm, hs.unit, hs.trans, hs.tr]

lemma flat_scalar :
    Change.lowScalar 1 (long3 s.x (-(adjust s.a))) s.gamma = s.amp * s.t ^ 2 := by
  simp only [Change.lowScalar, long3, x, adjust, a,
    Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, Pi.smul_apply, Matrix.trace,
    diag_apply, one_apply, of_apply, gamma, amp]
  tensor_ring [hs.symm, hs.unit, hs.trans, hs.tr]

/-! ## Return to coordinate frame -/

variable {c r h : Mat 3 3} (hcr : c * r = 1) (hi : h⁻¹ = r * rᵀ)
include hcr hi

lemma principalH_pull (hd : 0 < h.det) :
    bil (fderiv ℝ toH h (pull s.a c)) (s.cov c) (s.cov c) = 0 := by
  rw [d_toH hd.ne', toK_pull hcr hi, smul_bil, cov, bil_up hcr,
    ← x, principal_a s hs, mul_zero]

lemma principalK_pull :
    toK h (pull s.b c) *ᵥ s.cov c = 0 := by
  rw [toK_pull hcr hi, cov, up_vec hcr, ← x, principal_b s hs, mulVec_zero]

lemma stress_pull (hd : 0 < h.det) :
    Change.lower 0
      ((toH h, toK h (pull s.b c)), long3 (s.cov c) (fderiv ℝ toH h (pull s.a c))) =
      (-s.amp) • (-2 * h.det * s.t ^ 2, s.t • (h⁻¹ *ᵥ s.cov c)) := by
  have e : Change.gamma h (long3 (s.cov c) (pull s.a c)) =
      pullGamma c r s.gamma := by
    funext k i j
    exact s.gamma_eq hcr hi hs k i j
  rw [lower_plane hd]
  simp only [toK_pull hcr hi, e, extrinsic_pull hcr hi]
  rw [cov, ← x, lowScalar_pull hcr hi, lowMom_pull hcr, inv_vec hcr hi,
    flat_ext s hs, flat_mom s hs, flat_scalar s hs, mulVec_smul, mul_smul]
  exact Prod.ext (by rw [Prod.smul_fst, smul_eq_mul]; dsimp; ring) rfl

end Shape

/-! ## Apply to polarized profiles -/

section
variable {h : Mat 3 3} {η : V 3} (hp : h.PosDef)
include hp

lemma det_pos : 0 < h.det := by
  rw [← cholesky_spec hp, det_mul, det_transpose]
  exact mul_pos (det_cholesky_pos hp) (det_cholesky_pos hp)

lemma cr : cholesky h * (cholesky h)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_det_cholesky hp)

variable [LiftAPI] (he : η ≠ 0) (v : Pol) (l : V 4)
include he

lemma principalH : bil (encH h η v l) η η = 0 := by
  have e := Shape.principalH_pull _ (shape_tt hp he v l) (cr hp) (chol_inv hp) (det_pos hp)
  rw [shape_cov hp, ← ac_shape hp he] at e
  exact e

lemma principalK : encK h η v l *ᵥ η = 0 := by
  have e := Shape.principalK_pull _ (shape_tt hp he v l) (cr hp) (chol_inv hp)
  rw [shape_cov hp, ← bc_shape hp he] at e
  exact e

lemma stress : Change.lower 0 ((toH h, encK h η v l), long3 η (encH h η v l)) =
    (-tone h η v) • src h η := by
  have a : (shape h η v l).amp = tone h η v := by
    simp only [tone, dotPol, dot, sum3_eq]
    rfl
  have e := Shape.stress_pull _ (shape_tt hp he v l) (cr hp) (chol_inv hp) (det_pos hp)
  rw [shape_cov hp, ← ac_shape hp he, ← bc_shape hp he, a] at e
  exact e

end

public section

theorem makePlaneAPI [SecondAPI] [LiftAPI] : API where
  wav_eq_freq := wav_eq_freq
  size_eq_normal := size_eq_normal
  profile_eq := profile_eq
  linear_profile := linear_profile
  cd_profile := cd_profile
  cd_mode := cd_mode
  mode_smul := mode_smul
  slice_mode := fun _ _ => slice_mode _ _
  sliceData_eq := sliceData_eq
  kData_mode := fun hg _ => kData_mode hg _
  cd_put := cd_put
  d_put := d_put
  put_boost := put_boost
  leg_response := leg_response
  spin_response := spin_response
  d_toH := d_toH
  principalH := fun hp => principalH hp
  principalK := fun hp => principalK hp
  stress := fun hp => stress hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Plane.Calc.makePlaneAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc

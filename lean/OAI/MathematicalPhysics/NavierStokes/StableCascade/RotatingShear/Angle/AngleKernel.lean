module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.AngleAPI
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.BasicAlgebra
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The shear profile

Paper IV, CF. Metric formulation and shear-coordinate reduction of the
kernel seen by the scanner. Here

* `Ivar` is the pair (variation of metric, scalar amplitude).
* `M P u H` is the linearized signal at metric `P`, ray vector `u`,
  and input `H : Ivar`.
* `ray y q = (-y, 1, q)`. For scanner parameter `s` and ray parameter
  `b`, one passes to shear coordinates in `M`; the ray in those coordinates
  has `y = b-s`.
* `profile` is this reduced kernel, also preconditioned on the output side.
  It only depends on `s` and `b` through `y`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear.Angle

open Analysis.AsymptoticField Set Matrix
open scoped Matrix.Norms.Elementwise FastCol FastMatrix

attribute [scoped trop_rule] norm_matMul_le Matrix.norm_transpose

variable [Scale]

/-! ### Density: powers of inverse square root -/

def density (j : ℕ) (d : 𝓡) : 𝓡 :=
  (csqrt d)⁻¹ ^ (2 * j + 1)

theorem density_pos (j : ℕ) {d : 𝓡} (hd : 0 < d) : 0 < density j d :=
  pow_pos (inv_pos.mpr (csqrt_pos.mpr hd)) _

theorem density_step (j : ℕ) {d : 𝓡} (hd : 0 < d) :
    density j d = d * density (j + 1) d := by
  unfold density
  rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add _ 2,
      inv_pow _ 2, sq_csqrt hd.le, mul_inv_cancel_left₀ hd.ne']

theorem density_reg (j : ℕ) : RegularOn (density j) (Ioi 0) :=
  (regularOn_csqrt.inv (fun _ hd => (csqrt_pos.mpr hd).ne')).pow _

def factor (j : ℕ) : 𝓡 := -((2 * j : 𝓡) + 1) / 2

theorem density_deriv (j : ℕ) {d : 𝓡} (hd : 0 < d) :
    HasDerivAt (density j) (factor j * density (j + 1) d) d := by
  have h := ((hasDerivAt_csqrt hd).inv (csqrt_pos.mpr hd).ne').pow (2 * j + 1)
  simp only [Nat.add_sub_cancel, Pi.inv_apply, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] at h
  apply h.congr_deriv
  rw [density, factor, mul_inv]
  ring

theorem density_jet (j : ℕ) {d : 𝓡} (hd : 0 < d) :
    JetBound {v | ‖v‖ ≤ ‖d‖} (density j) d (‖csqrt d‖⁻¹ ^ (2 * j + 1)) :=
  ((cjet_csqrt hd).inv (csqrt_pos.mpr hd).ne' le_rfl).pow _

def base (y q : 𝓡) : 𝓡 := 1 + y ^ 2 + q ^ 2

theorem base_one (y q : 𝓡) : 1 ≤ base y q :=
  (le_add_of_nonneg_right (sq_nonneg y)).trans (le_add_of_nonneg_right (sq_nonneg q))

theorem base_pos (y q : 𝓡) : 0 < base y q := zero_lt_one.trans_le (base_one ..)

/-! ### Kernel definitions -/

/-- Variation of metric and scalar amplitude. -/
abbrev Ivar := AsymptoticMatrix3 × 𝓡

def gram (A : AsymptoticMatrix3) := Aᵀ * A

def quad (P : AsymptoticMatrix3) (u : AsymptoticVector3) : 𝓡 := u ⬝ᵥ P *ᵥ u

def ray (y q : 𝓡) : AsymptoticVector3 := ![-y, 1, q]

/-- Variation of density, including scalar amplitude. -/
def vd (j : ℕ) (P : AsymptoticMatrix3) (u : AsymptoticVector3) (H : Ivar) : 𝓡 :=
  H.2 * density j (quad P u) +
    quad H.1 u * (factor j * density (j + 1) (quad P u))

/-- Linearized signal, before time integration. -/
def M (P : AsymptoticMatrix3) (u : AsymptoticVector3) (H : Ivar) : AsymptoticMatrix3 :=
  (3 * vd 2 P u H) • vecMulVec u u - vd 1 P u H • P⁻¹ +
    density 1 (quad P u) • (P⁻¹ * H.1 * P⁻¹)

/-- Output-side preconditioning. -/
def boost (y : 𝓡) (P : AsymptoticMatrix3) : AsymptoticMatrix3 := shear y * P * (shear y)ᵀ

/-- Signal profile in shear coordinates. -/
def profile (P : AsymptoticMatrix3) (y q : 𝓡) (H : Ivar) : AsymptoticMatrix3 :=
  boost y (M P (ray y q) H)

variable (A P Q : AsymptoticMatrix3) (u : AsymptoticVector3) (b s y q : 𝓡)

/-! ### Metric and norm -/

theorem quad_gram : quad (gram A) u = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
  rw [quad, gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_add : quad (P + Q) u = quad P u + quad Q u := by
  simp only [quad, add_mulVec, dotProduct_add]

theorem quad_sub : quad (P - Q) u = quad P u - quad Q u := by
  simp only [quad, sub_mulVec, dotProduct_sub]

theorem quad_smul : quad (b • P) u = b * quad P u := by
  simp only [quad, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem norm_quad_gram : ‖quad (gram A) u‖ = ‖A *ᵥ u‖ ^ 2 := by
  rw [quad_gram, norm_dotProduct_self]

theorem quad_gram_pos {A : AsymptoticMatrix3} {u : AsymptoticVector3} (h : A.det ≠ 0) (hu : u ≠ 0) :
    0 < quad (gram A) u := by
  rw [quad_gram]
  exact asymptoticVector_dot_self_pos (mt (Matrix.eq_zero_of_mulVec_eq_zero h) hu)

theorem ray_norm : max 1 ‖y‖ ≤ ‖ray y q‖ := by
  apply max_le
  · exact norm_one (α := 𝓡) ▸ norm_le_pi_norm (ray y q) 1
  · simpa only [show ray y q 0 = -y from rfl, norm_neg] using norm_le_pi_norm (ray y q) 0

theorem ray_ne : ray y q ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_left ..).trans (ray_norm y q)))

theorem ray_shift : ray y q = ray y 0 + q • asymptoticUnitVec 2 := by
  ext i
  fin_cases i <;> simp [ray, asymptoticUnitVec]

theorem quad_one_ray : quad 1 (ray y q) = base y q := by
  rw [quad, one_mulVec, dotProduct, Fin.sum_univ_three]
  change -y * -y + 1 * 1 + q * q = _
  simp [base, sq, add_comm]

/-! ### Shear calculus and covariance -/

theorem shear_zero : shear 0 = 1 := one_fin_three.symm

theorem shear_mul : shear b * shear s = shear (b + s) := by
  simp only [shear, mul_fin_three, mul_one, one_mul, mul_zero, zero_mul, zero_add, add_zero]
  rw [add_comm s b]

theorem shear_det : (shear s).det = 1 := by simp [shear, det_fin_three]

theorem shear_cancel : shear (-s) * shear s = 1 := by rw [shear_mul, neg_add_cancel, shear_zero]

theorem shear_inv : (shear s)⁻¹ = shear (-s) :=
  inv_eq_left_inv (shear_cancel s)

theorem norm_shear : ‖shear s‖ ≤ max 1 ‖s‖ := by
  refine (Matrix.norm_le_iff (zero_le_one.trans (le_max_left ..))).mpr fun i j => ?_
  have h1 : ‖(1 : 𝓡)‖ ≤ max 1 ‖s‖ := by rw [norm_one]; exact le_max_left ..
  have h0 : ‖(0 : 𝓡)‖ ≤ max 1 ‖s‖ := by rw [norm_zero]; exact zero_le_one.trans (le_max_left ..)
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact le_max_right 1 ‖s‖

theorem shear_line : shear s = 1 + s • (shear 1 - 1) := by
  simp [shear, one_fin_three]

theorem norm_delta : ‖shear 1 - 1‖ ≤ 1 := by trop [norm_shear 1]

theorem shear_regular : Regular shear := by
  rw [funext shear_line]
  exact (RegularOn.const _).add (RegularOn.id.smul (.const _))

theorem shear_band {W : Window} {f : 𝓡 → 𝓡} {m : ℝ} (hf : Band W f m) (hm : 1 ≤ m) :
    Band W (fun t => shear (f t)) m := by
  rw [funext (fun t => shear_line (f t))]
  exact ((Band.const 1).add (hf.smul (.const _))).mono (by trop [norm_delta, hm])

theorem shear_action (x : AsymptoticVector3) :
    shear s *ᵥ x = x + s • Pi.single 0 (x 1) := by
  ext i
  fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem shear_ray : shear s *ᵥ ray b q = ray (b - s) q := by
  rw [shear_action]
  ext i
  fin_cases i <;> simp [ray, sub_eq_add_neg, add_comm]

theorem shear_asymptoticUnitVec : shear s *ᵥ asymptoticUnitVec 2 = asymptoticUnitVec 2 := by
  rw [shear_action]; simp [asymptoticUnitVec]

theorem boost_add : boost y (P + Q) = boost y P + boost y Q := by
  unfold boost
  rw [Matrix.mul_add, Matrix.add_mul]

theorem boost_sub : boost y (P - Q) = boost y P - boost y Q := by
  unfold boost
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem boost_smul : boost y (b • P) = b • boost y P := by
  unfold boost
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem boost_comp : boost y (boost s P) = boost (y + s) P := by
  simp only [boost, ← shear_mul, transpose_mul, Matrix.mul_assoc]

theorem boost_dyad :
    boost y (vecMulVec u u) = vecMulVec (shear y *ᵥ u) (shear y *ᵥ u) := by
  rw [boost, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem reduced_gram : reduced s (gram A) = gram (A * shear (-s)) := by
  simp only [reduced, gram, transpose_mul, Matrix.mul_assoc]

theorem quad_reduced : quad (reduced s P) (shear s *ᵥ u) = quad P u := by
  unfold quad reduced
  have h : shear (-s) *ᵥ shear s *ᵥ u = u := by
    rw [mulVec_mulVec, shear_cancel, one_mulVec]
  rw [← mulVec_mulVec, h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h]

theorem inv_reduced : (reduced s P)⁻¹ = boost s P⁻¹ := by
  simp only [reduced, boost, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
    shear_inv, neg_neg, Matrix.mul_assoc]

private theorem shear_left :
    shear (-s) * (shear s * P) = P := by
  rw [← Matrix.mul_assoc, shear_cancel, Matrix.one_mul]

private theorem shear_right :
    (shear s)ᵀ * ((shear (-s))ᵀ * P) = P := by
  rw [← Matrix.mul_assoc, ← transpose_mul, shear_cancel, transpose_one, Matrix.one_mul]

theorem unreduce : (shear s)ᵀ * reduced s P * shear s = P := by
  simp only [reduced, Matrix.mul_assoc, shear_right, shear_cancel, Matrix.mul_one]

theorem trace_reduced : ((reduced s P)⁻¹ * reduced s Q).trace = (P⁻¹ * Q).trace := by
  rw [inv_reduced]
  simp only [boost, reduced, Matrix.mul_assoc, shear_right]
  rw [← Matrix.mul_assoc P⁻¹, ← Matrix.mul_assoc, trace_mul_comm, shear_left]

theorem double_reduced :
    (reduced s P)⁻¹ * reduced s Q * (reduced s P)⁻¹ = boost s (P⁻¹ * Q * P⁻¹) := by
  rw [inv_reduced]
  simp only [boost, reduced, Matrix.mul_assoc, shear_left, shear_right]

variable (H J : Ivar) (j : ℕ)

theorem M_reduced :
    M (reduced s P) (shear s *ᵥ u) (reduced s H.1, H.2) = boost s (M P u H) := by
  rw [M, double_reduced, inv_reduced]
  simp only [M, vd, quad_reduced, boost_add, boost_sub, boost_smul, boost_dyad]

theorem profile_reduced :
    profile (reduced s P) (b - s) q (reduced s H.1, H.2) = boost b (M P (ray b q) H) := by
  rw [profile, ← shear_ray, M_reduced, boost_comp, sub_add_cancel]

/-! ### Linearity and regularity -/

theorem vd_add : vd j P u (H + J) = vd j P u H + vd j P u J := by
  simp only [vd, Prod.snd_add, Prod.fst_add, quad_add, add_mul]
  exact add_add_add_comm ..

theorem vd_smul : vd j P u (b • H) = b * vd j P u H := by
  simp only [vd, Prod.smul_snd, Prod.smul_fst, quad_smul, smul_eq_mul, mul_add, mul_assoc]

theorem M_add : M P u (H + J) = M P u H + M P u J := by
  simp only [M, vd_add, add_smul, Prod.fst_add, mul_add, add_mul, smul_add]
  rw [add_sub_add_comm, add_add_add_comm]

theorem M_smul : M P u (b • H) = b • M P u H := by
  simp only [M, vd_smul, Prod.smul_fst, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub]
  rw [mul_left_comm 3, mul_smul b, mul_smul b, smul_comm _ b]

theorem profile_add :
    profile P y q (H + J) = profile P y q H + profile P y q J := by
  simp only [profile, M_add, boost_add]

theorem profile_smul : profile P y q (b • H) = b • profile P y q H := by
  simp only [profile, M_smul, boost_smul]

theorem boost_lin : Lin (boost y) (‖shear y‖ ^ 2) where
  ni := ((NearlyInternalOn.const _).matMul .id).matMul (.const _)
  add _ _ := boost_add ..
  smul _ _ := boost_smul ..
  bound P := by unfold boost; trop []
  nonneg := sq_nonneg _

/-- Nonsingular metric, positive on rays. -/
structure Pos (P : AsymptoticMatrix3) : Prop where
  det : P.det ≠ 0
  ray : ∀ y q, 0 < quad P (Angle.ray y q)

theorem Pos.gram {A : AsymptoticMatrix3} (h : A.det ≠ 0) : Pos (Angle.gram A) where
  det := by rw [Angle.gram, det_mul, det_transpose]; exact mul_ne_zero h h
  ray _ _ := quad_gram_pos h (ray_ne _ _)

theorem Pos.one : Pos 1 where
  det := by simp
  ray _ _ := by rw [quad_one_ray]; exact base_pos ..

section NI
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {S : Set X} {P : X → AsymptoticMatrix3} {y q : X → 𝓡} {H : X → Ivar}

theorem ni_ray (hy : NearlyInternalOn y S) (hq : NearlyInternalOn q S) :
    NearlyInternalOn (fun t => ray (y t) (q t)) S := by
  refine .pi fun i => ?_
  fin_cases i
  · exact hy.neg
  · exact .const _
  · exact hq

private theorem ni_quad {u : X → AsymptoticVector3}
    (hp : NearlyInternalOn P S) (hu : NearlyInternalOn u S) :
    NearlyInternalOn (fun t => quad (P t) (u t)) S :=
  hu.dot (hp.mulVec hu)

theorem ni_M (hp : NearlyInternalOn P S) (pos : ∀ t ∈ S, Pos (P t))
    (hy : NearlyInternalOn y S) (hq : NearlyInternalOn q S) (hh : NearlyInternalOn H S) :
    NearlyInternalOn (fun t => M (P t) (ray (y t) (q t)) (H t)) S := by
  have hu := ni_ray hy hq
  have hi := hp.matInv (fun t ht => (pos t ht).det)
  have d j := (density_reg j).ni.comp (ni_quad hp hu) (fun t ht => (pos t ht).ray ..)
  have v j : NearlyInternalOn (fun t => vd j (P t) (ray (y t) (q t)) (H t)) S :=
    (hh.snd.mul (d j)).add ((ni_quad hh.fst hu).mul (.mul (.const _) (d _)))
  exact ((((NearlyInternalOn.const _).mul (v 2)).smul (hu.vecMulVec hu)).sub ((v 1).smul hi)).add
    ((d 1).smul ((hi.matMul hh.fst).matMul hi))

theorem ni_profile (hp : NearlyInternalOn P S) (pos : ∀ t ∈ S, Pos (P t))
    (hy : NearlyInternalOn y S) (hq : NearlyInternalOn q S) (hh : NearlyInternalOn H S) :
    NearlyInternalOn (fun t => profile (P t) (y t) (q t) (H t)) S := by
  have h := shear_regular.ni.after hy
  exact (h.matMul (ni_M hp pos hy hq hh)).matMul h.transpose

end NI

end StableCascade.RotatingShear.Angle

end

end OAI.MathematicalPhysics.NavierStokes

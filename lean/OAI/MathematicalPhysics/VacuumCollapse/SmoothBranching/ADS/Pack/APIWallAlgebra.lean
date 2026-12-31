module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Algebra of the Hermitian pairing over a wall period

See ADS qpackwall. This includes expressing the real pairing against
an actual wall trace by taking twice the real part in the Hermitian pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate Matrix

variable [Zoom]

theorem wwip_add_left (f g h : WallFn) : wwip (f + g) h = wwip f h + wwip g h := by
  simp only [wwip, Pi.add_apply, kip_add_left, integralZ_add]

theorem wwip_add_right (f g h : WallFn) : wwip f (g + h) = wwip f g + wwip f h := by
  simp only [wwip, Pi.add_apply, kip_add_right, integralZ_add]

theorem wwip_real_left (c : K) (f g : WallFn) : wwip (c • f) g = c • wwip f g := by
  simp only [wwip, Pi.smul_apply, kip_real_left, integralZ_smul]

theorem wwip_real_right (f : WallFn) (c : K) (g : WallFn) : wwip f (c • g) = c • wwip f g := by
  simp only [wwip, Pi.smul_apply, kip_real_right, integralZ_smul]

theorem wwip_smul_left (c : KC) (f g : WallFn) : wwip (c • f) g = conj c * wwip f g := by
  simp only [wwip, Pi.smul_apply, kip_smul_left, integralZ_const_mul_c]

theorem wwip_smul_right (f : WallFn) (c : KC) (g : WallFn) : wwip f (c • g) = c * wwip f g := by
  simp only [wwip, Pi.smul_apply, kip_smul_right, integralZ_const_mul_c]

theorem wwip_conj_symm (f g : WallFn) : conj (wwip g f) = wwip f g := by
  simp only [wwip, conj_integralZ, kip_conj_symm]

/-- Curried wall pairing as a bilinear map over K. -/
@[expose]
def wwipLinear : WallFn →ₗ[K] WallFn →ₗ[K] KC where
  toFun f :=
    { toFun := wwip f
      map_add' := wwip_add_right f
      map_smul' := wwip_real_right f }
  map_add' f g := LinearMap.ext (wwip_add_left f g)
  map_smul' c f := LinearMap.ext (wwip_real_left c f)

@[simp] theorem wwipLinear_apply (f g : WallFn) : wwipLinear f g = wwip f g := rfl

@[simp] theorem wwip_zero_left (g : WallFn) : wwip 0 g = 0 :=
  map_zero (wwipLinear.flip g)

@[simp] theorem wwip_zero_right (f : WallFn) : wwip f 0 = 0 :=
  map_zero (wwipLinear f)

@[simp] theorem wwip_neg_left (f g : WallFn) : wwip (-f) g = -wwip f g :=
  map_neg (wwipLinear.flip g) f

@[simp] theorem wwip_neg_right (f g : WallFn) : wwip f (-g) = -wwip f g :=
  map_neg (wwipLinear f) g

theorem wwip_sub_left (f g h : WallFn) : wwip (f - g) h = wwip f h - wwip g h :=
  map_sub (wwipLinear.flip h) f g

theorem wwip_sub_right (f g h : WallFn) : wwip f (g - h) = wwip f g - wwip f h :=
  map_sub (wwipLinear f) g h

theorem kip_kWall (z : WallOsc) (x : KCyl) (g : Matrix (Fin 3) (Fin 3) K) :
    2 * (kip (Grav.kWall z x) (g.map KC.ofK)).re =
      (gᵀ * Grav.kWallReal z x).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    kip_matrix, Matrix.map_apply, kip_kc, KC.re_sum, KC.mul_re, KC.conj_re, KC.ofK_re,
    KC.ofK_im, mul_zero, sub_zero, Finset.mul_sum, Grav.kWallReal, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

theorem wwip_kWall (z : WallOsc) (g : KCyl → Matrix (Fin 3) (Fin 3) K) :
    2 * (wwip (Grav.kWall z) (fun x => (g x).map KC.ofK)).re =
      ∫ᶻ t in 0..(2 * K.pi), ∫ᶻ v, ((g (t, v))ᵀ * Grav.kWallReal z (t, v)).trace ∂kArea2 := by
  simp only [wwip, re_integralZ, ← integralZ_const_mul, kip_kWall]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

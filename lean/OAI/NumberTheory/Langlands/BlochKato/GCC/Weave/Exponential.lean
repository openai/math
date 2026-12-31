module

public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.MatLie.Banach

/-!
# Covariance along exponentials
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

open NormedSpace
open LieAlg (Ad)

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

attribute [local instance 80] MatLie.ratAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private theorem deriv_ad (X Y : LieAlg G) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Ad (LieAlg.exp (u • X)) Y)
      ⁅X, Ad (LieAlg.exp (t • X)) Y⁆ t := by
  have h := LieAlg.hasDerivAt_Ad_exp X (Ad (LieAlg.exp (t • X)) Y)
  have a := ((show t-t = (0:ℝ) by simp).symm ▸ h).scomp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def, ←LieAlg.Ad_mul, ←LieAlg.exp_add_smul] using a

theorem exp_mul_neg (a : A) : exp a * exp (-a) = 1 := by
  rw [←exp_add_of_commute (Commute.refl a).neg_right,add_neg_cancel,exp_zero]

/-- True for a Lie hom to a real Banach algebra; we use with endomorphisms. -/
theorem exp_covariant (D : LieAlg G →ₗ⁅ℝ⁆ A) (X Y : LieAlg G) :
    exp (D X) * D Y = D (Ad (LieAlg.exp X) Y) * exp (D X) := by
  let a := D X
  let u (t : ℝ) := D (Ad (LieAlg.exp (t • X)) Y)
  let z (t : ℝ) := exp (t • -a) * u t * exp (t • a)
  have dz (t : ℝ) : HasDerivAt z 0 t := by
    have du : HasDerivAt u (a * u t - u t * a) t := by
      have h := D.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (deriv_ad X Y t)
      rwa [show a * u t - u t * a =
          D ⁅X, Ad (LieAlg.exp (t • X)) Y⁆ from (D.map_lie ..).symm]
    convert! ((hasDerivAt_exp_smul_const (-a) t).mul du).mul (hasDerivAt_exp_smul_const' a t) using 1
    simp only [Pi.mul_apply,add_mul,mul_sub,sub_mul,mul_assoc,mul_neg,neg_mul]
    abel
  have h := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt) (fun t => (dz t).deriv) 0 1
  simp only [z,u,one_smul,zero_smul,exp_zero,LieAlg.exp_zero,LieAlg.Ad_one,one_mul,mul_one] at h
  rw [h,←mul_assoc,←mul_assoc,exp_mul_neg,one_mul]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

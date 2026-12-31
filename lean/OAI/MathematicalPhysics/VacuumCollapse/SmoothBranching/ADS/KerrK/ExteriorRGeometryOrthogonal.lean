module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs

/-!
# Exact Kerr orthogonality

The radial and sagittal directions in the spatial meridian plane
do not couple to time or azimuthal directions. These exact cancellations
are useful for estimates also in perturbations of Kerr; we phrase them
without any latitude convention on-axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ext.Relay AxK
open Ultra ZoomCalc
open scoped Matrix

variable [Zoom]

private lemma rank_one (x y z : KV 4) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

private lemma radial (x : KV 4) : axis x ⬝ᵥ dr x = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  change 0 * 0 + -x 2 * ((srad x)⁻¹ * x 1) + x 1 * ((srad x)⁻¹ * x 2) +
    0 * ((srad x)⁻¹ * x 3) = 0
  ring

private lemma adjust_fix (a : K) {x y : KV 4} (hy : axis x ⬝ᵥ y = 0) :
    (adjust a x)ᵀ *ᵥ y = y := by
  rw [adjust, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    rank_one, hy, zero_smul, smul_zero, sub_zero]

/-- On spatial vectors orthogonal to the axial field the matrix action
is a scalar times the identity plus a radial rank-one term. -/
theorem bl_meridian (a : K) {x h : KV 4} (h0 : h 0 = 0) (ha : axis x ⬝ᵥ h = 0) :
    bl a x *ᵥ h =
      (sigma a x / delta a (srad x)) • ((dr x ⬝ᵥ h) • dr x) +
      sigma a x • ((srad x ^ 2)⁻¹ • (h - (dr x ⬝ᵥ h) • dr x)) := by
  have ht : dt ⬝ᵥ h = 0 := by
    rw [dotProduct, Fin.sum_univ_four]
    change 1 * h 0 + 0 * h 1 + 0 * h 2 + 0 * h 3 = 0
    simp [h0]
  have hg : gamma a x ⬝ᵥ h = 0 := by
    rw [gamma, axialForm, sub_dotProduct, smul_dotProduct, smul_dotProduct, ha, ht,
      smul_zero, smul_zero, sub_zero]
  have hj : adjust a x *ᵥ h = h := by
    rw [adjust, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rank_one, hg,
      zero_smul, smul_zero, sub_zero]
  simp only [bl, unitAngular, square, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, rank_one, ← Matrix.mulVec_mulVec, hj, ht, hg, zero_smul, smul_zero,
    sub_zero]
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, adjust_fix a ha,
    adjust_fix a (radial x)]

theorem bl_split (a : K) {x v h : KV 4}
    (hv : dr x ⬝ᵥ v = 0) (h0 : h 0 = 0) (ha : axis x ⬝ᵥ h = 0) (hp : v ⬝ᵥ h = 0) :
    Geod.bil (bl a x) v h = 0 := by
  rw [dotProduct_comm] at hv
  simp only [Geod.bil, bl_meridian a h0 ha, dotProduct_add, dotProduct_smul, dotProduct_sub, hp,
    hv, smul_zero, sub_zero, add_zero]

theorem bl_rad (a : K) {x v : KV 4} (hv : dr x ⬝ᵥ v = 0) :
    Geod.bil (bl a x) v (dr x) = 0 :=
  bl_split a hv rfl (radial x) ((dotProduct_comm ..).trans hv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK

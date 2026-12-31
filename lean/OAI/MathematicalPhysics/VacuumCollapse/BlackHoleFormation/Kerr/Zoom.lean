module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs

/-!
# Dilation of the compactified cylinder

Used to state estimates near spatial infinity. The flat metric `sky` is invariant
under these dilations.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped ContDiff

/-- Dilation (typically new unit-size region to original coordinates). -/
def zoom (c : ℝ) (z : V 4) : V 4 :=
  polar (c * z 0) (c⁻¹ * x z) (ang z)

/-- Minkowski metric in compactified retarded (`s=1`) or advanced (`s=-1`)
coordinates. -/
def sky (s : ℝ) (z : V 4) : Mat 4 4 :=
  Model.gShift (tx (-1) 0) z s 0

lemma zoom_time (c : ℝ) (z : V 4) : zoom c z 0 = c * z 0 := rfl

lemma zoom_one (z : V 4) : zoom 1 z = z := by
  rw [zoom, inv_one, one_mul, one_mul, polar_repr]

variable {c : ℝ} {z : V 4} {k : ℕ∞ω}

lemma x_zoom (hz : x z < 2) (h : c⁻¹ * x z < 2) :
    x (zoom c z) = c⁻¹ * x z :=
  x_polar _ h (rad_ang hz)

lemma ang_zoom (hz : x z < 2) (h : c⁻¹ * x z < 2) :
    ang (zoom c z) = ang z :=
  ang_polar _ h (rad_ang hz)

lemma zoom_mul (hz : x z < 2) (h : c⁻¹ * x z < 2) (d : ℝ) :
    zoom (d * c) z = zoom d (zoom c z) := by
  conv_rhs => rw [zoom]
  rw [zoom_time, x_zoom hz h, ang_zoom hz h, zoom, mul_inv, mul_assoc, mul_assoc]

lemma zoom_inv (hz : x z < 2) (h : c⁻¹ * x z < 2) (hc : c ≠ 0) :
    zoom c⁻¹ (zoom c z) = z := by
  rw [← zoom_mul hz h, inv_mul_cancel₀ hc, zoom_one]

lemma contDiffAt_zoom (c : ℝ) (hz : x z < 2) :
    ContDiffAt ℝ k (zoom c) z :=
  contDiffAt_polar (contDiffAt_const.mul (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt)
    (contDiffAt_const.mul (contDiffAt_x hz)) (contDiffAt_ang hz)

lemma fderiv_zoom (hz : x z < 2) (h : c⁻¹ * x z < 2) (v : V 4) :
    fderiv ℝ (zoom c) z v =
      dpolar (zoom c z) (c * v 0) (c⁻¹ * fderiv ℝ x z v) (fderiv ℝ ang z v) := by
  let l (s : ℝ) := z + s • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have e : l 0 = z := by simp only [l, zero_smul, add_zero]
  have ht : HasDerivAt (fun s => c * l s 0) (c * v 0) 0 :=
    ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hl).const_mul c
  have hz' : x (l 0) < 2 := e.symm ▸ hz
  have hx := ((differentiableAt_x hz').hasFDerivAt.comp_hasDerivAt 0 hl).const_mul c⁻¹
  have ha := (differentiableAt_ang hz').hasFDerivAt.comp_hasDerivAt 0 hl
  have dl := hasDerivAt_polar ht hx ha (show c⁻¹ * x (l 0) < 2 by rwa [e]) (rad_ang hz')
  have d := (((contDiffAt_zoom c hz').differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl).unique dl
  simpa only [e, Function.comp_apply] using! d

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

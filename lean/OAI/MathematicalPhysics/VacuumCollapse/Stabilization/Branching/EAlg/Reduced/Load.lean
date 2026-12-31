module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Stress slots for the IV reduction

Allow both densitized stress (as in the earlier SmoothBranching reduction) and
covariant stress (for Ha2.1's constraint feedback). The latter is converted
pointwise by the current metric. Using the metric body suffices for this, by
conformal invariance of `raise` in four dimensions.
-/

set_option autoImplicit false

public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-- Dual-density and covariant slots respectively. -/
abbrev LoadPair := G × G

def sendRaise (u : G) : G →L[ℝ] G :=
  (raise (body u)).mulVecLin.toContinuousLinearMap

def sendLower (u : G) : G →L[ℝ] G :=
  ((raise (body u))⁻¹).mulVecLin.toContinuousLinearMap

/-- Assemble stress in dual-density representation. -/
def loadT (u : G) : LoadPair →L[ℝ] G :=
  ContinuousLinearMap.fst .. + (sendRaise u).comp (ContinuousLinearMap.snd ..)

theorem sendRaise_apply (u t) :
    sendRaise u t = raise (body u) *ᵥ t := by rw [sendRaise]; rfl

theorem sendLower_apply (u t) :
    sendLower u t = (raise (body u))⁻¹ *ᵥ t := by rw [sendLower]; rfl

theorem sendRaise_sendLower {u} (hu : Good u) (t) :
    sendRaise u (sendLower u t) = t :=
  mv_inv (raise_det hu.det_ne) t

theorem sendLower_sendRaise {u} (hu : Good u) (t) :
    sendLower u (sendRaise u t) = t :=
  inv_mv (raise_det hu.det_ne) t

theorem loadT_apply (u t) :
    loadT u t = t.1 + sendRaise u t.2 := by rw [loadT]; rfl

theorem loadT_dual (u t) : loadT u (t, 0) = t := by
  rw [loadT_apply, map_zero, add_zero]

theorem loadT_cov (u t) : loadT u (0, t) = sendRaise u t := zero_add _

theorem sendRaise_congr {u v} (h : body u = body v) : sendRaise u = sendRaise v := by
  unfold sendRaise
  rw [h]

theorem sendRaise_shift (u) (r : ℝ) : sendRaise (u + r • scale) = sendRaise u :=
  sendRaise_congr (body_shift u r)

theorem sendLower_congr {u v} (h : body u = body v) : sendLower u = sendLower v := by
  unfold sendLower
  rw [h]

theorem sendLower_shift (u) (r : ℝ) : sendLower (u + r • scale) = sendLower u :=
  sendLower_congr (body_shift u r)

theorem loadT_congr {u v} (h : body u = body v) : loadT u = loadT v := by
  unfold loadT
  rw [sendRaise_congr h]

theorem loadT_shift (u) (r : ℝ) : loadT (u + r • scale) = loadT u :=
  loadT_congr (body_shift u r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section CD
open SmoothBranching.Extensions

variable {u : E → G}

theorem sendRaise_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => sendRaise (u y)) x :=
  PDE.Ein.cd_of_eval fun _ =>
    (raise_cd (body_cd hu) h.det_ne).matrix_mulVec contDiffAt_const

theorem sendLower_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => sendLower (u y)) x :=
  PDE.Ein.cd_of_eval fun _ =>
    ((raise_cd (body_cd hu) h.det_ne).matrix_inv (raise_det h.det_ne)).matrix_mulVec
      contDiffAt_const

theorem loadT_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => loadT (u y)) x :=
  PDE.Ein.cd_of_eval fun _ =>
    contDiffAt_const.add ((sendRaise_cd hu h).clm_apply contDiffAt_const)

end CD

theorem sendRaise_diff {u} (hu : Good u) : DifferentiableAt ℝ sendRaise u :=
  (sendRaise_cd (n := 1) contDiffAt_id hu).differentiableAt (by decide)

theorem sendLower_diff {u} (hu : Good u) : DifferentiableAt ℝ sendLower u :=
  (sendLower_cd (n := 1) contDiffAt_id hu).differentiableAt (by decide)

theorem loadT_diff {u} (hu : Good u) : DifferentiableAt ℝ loadT u :=
  (loadT_cd (n := 1) contDiffAt_id hu).differentiableAt (by decide)

theorem fderiv_loadT {u} (hu : Good u) (v t) :
    fderiv ℝ loadT u v t = fderiv ℝ sendRaise u v t.2 := by
  have e : fderiv ℝ (fun z => loadT z t) u v =
      fderiv ℝ (fun z => sendRaise z t.2) u v := by
    simp only [loadT_apply, fderiv_const_add]
  rw [fderiv_clm_apply (loadT_diff hu) (differentiableAt_const t),
    fderiv_clm_apply (sendRaise_diff hu) (differentiableAt_const t.2)] at e
  simpa using e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

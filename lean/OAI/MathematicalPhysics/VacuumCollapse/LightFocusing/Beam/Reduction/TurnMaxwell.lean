module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnForms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Rotation covariance of the Maxwell extraction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily SmoothBranching.VRing

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.CEFE.Wave

variable (R : Mat 3 3)

lemma rotate_row_zero (m : Mat 4 4) :
    rotate R (m 0) = rotate R m 0 :=
  (rotate_four_zero R (show Frm (V 4) from m)).symm

lemma rotate_duals (x : MaxA) :
    rotate R (fun i => (x i).dual) = fun i => (rotate R x i).dual :=
  rotate_map_sp R (by poly_fam) (rotate_dual R) x

lemma rotate_lowLift (b) : rotate R (lowLift b) = lowLift (rotate R b) := by vring

namespace IsTurn

variable {R} (h : IsTurn R)
include h

lemma rotate_row_inv (m : Mat 4 4) :
    rotate R (m⁻¹ 0) = (rotate R m)⁻¹ 0 := by rw [rotate_row_zero, h.rotate_mat4_inv]

lemma rotate_rotA (n x) :
    rotate R (rotA n x) = rotA (rotate R n) (rotate R x) := by
  unfold rotA
  rw [rotate_duals, h.rotate_cross3]

lemma rotate_solveA (k w) :
    rotate R (solveA k w) = solveA (rotate R k) (rotate R w) := by
  simp only [solveA, denA, numA, map_smul, map_add, map_sub, rotate_four_zero, rotate_real,
    h.mdot_rotate, h.rotate_rotA, rotate_long3, h.rotate_contract3, tail_rotate]

lemma rotate_timeSolve (m w) :
    rotate R (timeSolve m w) = timeSolve (rotate R m) (rotate R w) := by
  unfold timeSolve
  rw [← tail_rotate, h.rotate_pull₁, rotate_join, map_zero, h.rotate_solveA, h.rotate_row_inv]

lemma rotate_diracSp (n p) :
    rotate R (diracSp n p) = diracSp (rotate R n) (rotate R p) := by
  simp only [diracSp, rotate_prod, rotate_join, rotate_real, rotate_four_zero, tail_rotate,
    map_add, map_sub, map_smul, h.dot_rotate, h.rotate_cross]

lemma rotate_dirac (k p) :
    rotate R (dirac k p) = dirac (rotate R k) (rotate R p) := by
  simp only [dirac, map_add, map_smul, rotate_four_zero, rotate_real, tail_rotate, h.rotate_diracSp]

lemma rotate_diracs (x : Frm (V 4)) (p) :
    rotate R (fun i => dirac (x i) p) = fun i => dirac (rotate R x i) (rotate R p) :=
  rotate_map R (g := fun k => dirac k (rotate R p)) (by unfold dirac diracSp; poly_fam)
    (fun k => h.rotate_dirac k p) _

lemma rotate_flatLegs : rotate R flatLegs = flatLegs := by
  rw [flatLegs, rotate_colegs, rotate_mat4, mul_one, h.block_right]

lemma rotate_hBuild (w p) :
    rotate R (hBuild w p) = hBuild (rotate R w) (rotate R p) := by
  unfold hBuild dColumn
  rw [map_add, h.rotate_diracs, h.rotate_hWedge, h.rotate_flatLegs]
  simp only [rotate_prod, map_zero]

lemma rotate_lowBit (v p) :
    rotate R (lowBit v p) = lowBit (rotate R v) (rotate R p) := by
  simp only [lowBit, rotate_prod, map_add, rotate_dual, h.rotate_skew]

lemma rotate_lowSlot (e y) :
    rotate R (lowSlot e y) = lowSlot (rotate R e) (rotate R y) :=
  h.rotate_w13 (by unfold lowBit; poly_fam) h.rotate_lowBit ..

lemma rotate_readH (y) :
    rotate R (readH y) = readH (rotate R y) := by
  have eq := congrArg (rotate R) (hBuild_eq y)
  rw [h.rotate_hBuild, map_sub, rotate_lowLift, h.rotate_lowSlot, h.rotate_flatLegs,
    ← hBuild_eq] at eq
  simpa only [readH_hBuild] using congrArg readH eq

lemma rotate_readAt (m y) :
    rotate R (readAt m y) = readAt (rotate R m) (rotate R y) := by
  unfold readAt
  rw [h.rotate_readH, h.rotate_pull₃, h.rotate_mat4_inv]

lemma rotate_EA (m y) :
    rotate R (EA m y) = EA (rotate R m) (rotate R y) := by
  unfold EA
  rw [h.rotate_timeSolve, h.rotate_readAt]

end IsTurn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

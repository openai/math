module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionBundles
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk

/-!
# Overlap identities for auxiliary components
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open Reduction SmoothBranching.Micro Pack

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) {i j : Disk Y} {x : V 3} {z : V 4}

lemma rot_overlap (h : Overlap i j 1 x) : IsTurn (a.rot i j x) := by
  obtain ⟨n, _, _, hn⟩ := h.lift le_rfl
  rw [← a.rot_per i j x n]
  exact a.rot_turn hn

lemma e_overlap (h : Overlap i j 1 (sp z)) :
    block (a.rot i j (sp z)) * a.e (trip i j z) * block (jmat i j (sp z)) = a.e z := by
  obtain ⟨n, _, _, hn⟩ := h.lift le_rfl
  have hc := a.e_cross (z := tx (z 0) (sp z + grid n)) (by rw [sp_tx]; exact hn)
  have e (x) : a.e (tx (z 0) (x + grid n)) = a.e (tx (z 0) x) := a.e_per ..
  rw [sp_tx, trip_tx, a.rot_per, jmat_per, move_grid, e, e, tx_sp] at hc
  exact hc

lemma F_move (h : Overlap i j 1 x) :
    (a.rot i j x)ᵀ * a.F x = a.F (move i j x) * jmat i j x := by
  rw [← a.F_cross i j x, ← mul_assoc, ← mul_assoc, (a.rot_overlap h).1, one_mul]

lemma P_move (h : Overlap i j 1 x) :
    (block (a.rot i j x))ᵀ * a.P x = a.P (move i j x) * block (jmat i j x) := by
  unfold P
  rw [← block_transpose, ← block_mul, a.F_move h, block_mul]

lemma P_trip (h : Overlap i j 1 (sp z)) :
    (block (a.rot i j (sp z)))ᵀ * a.P (sp z) =
      a.P (sp (trip i j z)) * jacmat (trip i j) z := by
  rw [a.P_move h, sp_trip, trip_jac]

open Matrix

lemma m_overlap (h : Overlap i j 1 (sp z)) :
    rotate (a.rot i j (sp z)) (a.m (trip i j z)) = a.m z := by
  have e : rotate (a.rot i j (sp z)) (a.m (trip i j z)) * a.P (sp z) = a.e z := by
    rw [rotate_mat4, mul_assoc, a.P_trip h, ← mul_assoc, mul_assoc (Reduction.block _),
      a.m_decomp, trip_jac, a.e_overlap h]
  change _ = a.e z * (a.P (sp z))⁻¹
  rw [← e, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.P_pos _).ne'), mul_one]

lemma m_coh (t) : a.Coh 1 (fun x => a.m (tx t x)) := by
  intro i j x h
  simpa only [sp_tx, trip_tx] using a.m_overlap (z := tx t x) (by simpa [sp_tx])

lemma ξ_move (h : Overlap i j 1 x) (η) :
    rotate (a.rot i j x) (a.ξ (move i j x) η) = a.ξ x ((jmat i j x)ᵀ *ᵥ η) := by
  have e := congrArg Matrix.transpose (a.F_move h)
  rw [transpose_mul, transpose_mul, transpose_transpose] at e
  have e' := congrArg (fun M => (a.F x)⁻¹ᵀ *ᵥ M *ᵥ a.ξ (move i j x) η) e
  rw [← mulVec_mulVec _ (jmat i j x)ᵀ, a.ξ_decomp, mulVec_mulVec, ← mul_assoc,
    ← transpose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.F_pos _).ne'),
    transpose_one, one_mul] at e'
  rw [rotate_v3]
  exact e'

lemma ξ_overlap {z : PS 3} (h : Overlap i j 1 z.1) :
    rotate (a.rot i j z.1) (a.ξ (jumpP i j z).1 (jumpP i j z).2) = a.ξ z.1 z.2 := by
  simp only [jumpP, a.ξ_move h, mulVec_mulVec, ← transpose_mul, jmat_left_inv,
    transpose_one, one_mulVec]

lemma f_overlap {t} {z : PS 3} (h : Overlap i j 1 z.1) :
    a.f (tx t z.1) z.2 = a.f (tx t (jumpP i j z).1) (jumpP i j z).2 := by
  obtain ⟨n, _, _, hn⟩ := h.lift le_rfl
  have hc := a.f_cross (z := tx t (z.1 + grid n)) (by rw [sp_tx]; exact hn)
    ((jmat j i (move i j z.1))ᵀ *ᵥ z.2)
  have e (x) : a.f (tx t (x + grid n)) = a.f (tx t x) := a.f_per ..
  rw [sp_tx, trip_tx, jmat_per, move_grid, e, e,
    mulVec_mulVec, ← transpose_mul, jmat_left_inv, transpose_one, one_mulVec] at hc
  exact hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

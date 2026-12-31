module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionEvalGauges
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPower
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnPhase
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferBundle

/-!
# Sync identities of the prescribed power spectrum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro Reduction Pack SmoothBranching.Stat.Rf

namespace Reduction

lemma GaugeIdentities.sing_turn [PrimitivesAPI] {m ξ} (g : GaugeIdentities m ξ)
    {R} (hR : IsTurn R) (σ) :
    mtx (rotate R) * sing m σ ξ =
    sing (rotate R m) σ (rotate R ξ) * mtx (rotate R) := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mtx_enc (rotate _).isLinear,
    sing_enc, sing_enc, g.song_turn hR]

end Reduction

namespace Auxiliary
open SmoothBranching

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)
variable {i j : Disk Y} {z : PS 3}

lemma length_jump (h : Overlap i j 1 z.1) : a.length (jumpP i j z) = a.length z := by
  unfold length
  rw [← (a.rot_overlap h).eucl_rotate, a.ξ_overlap h]

private lemma jumpP_rel (i j : Disk Y) (z : PS 3) :
    (jmat i j z.1)ᵀ *ᵥ (jumpP i j z).2 = z.2 := by
  simp only [jumpP, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, jmat_left_inv,
    Matrix.transpose_one, Matrix.one_mulVec]

variable (σ : Bool) (t : ℝ)

lemma flux_jump (h : Overlap i j 1 z.1) :
    a.flux σ t (jumpP i j z) = block (jmat i j z.1) *ᵥ a.flux σ t z := by
  have E : a.e (tx t z.1) =
      block (a.rot i j z.1) * (a.e (tx t (jumpP i j z).1) * block (jmat i j z.1)) := by
    simpa only [jumpP_fst, sp_tx, trip_tx, mul_assoc] using
      (a.e_overlap (z := tx t z.1) (by rw [sp_tx]; exact h)).symm
  have hR := a.rot_overlap h
  have e := raised_mul_block (a.adapt (tx t (jumpP i j z).1)).toTimeFrame
    (jmat_det_ne i j z.1) σ (jumpP i j z).2
  rw [jumpP_rel] at e
  have d : (jmat i j z.1).det = 1 := h.det le_rfl
  simp only [flux, E, hR.raised_left, Matrix.det_mul, block_det, d, hR.2,
    one_mul, mul_one, Matrix.mulVec_smul, e]

lemma price_jump (h : Overlap i j 1 z.1) :
    a.price σ t (jumpP i j z) = a.price σ t z := by
  have e := (a.f_overlap (t := t) (z := (z.1, phaseSign σ • z.2)) h).symm
  rw [jumpP_smul] at e
  rw [price, a.flux_jump σ t h, block_mulVec]
  change a.f (tx t (jumpP i j z).1) (phaseSign σ • (jumpP i j z).2) = _ at e
  rw [e]
  rfl

lemma lift_synced [PrimitivesAPI] {r} (hr : r ≤ 1) :
    Synced r (a.bundle Pol) (a.bundle State) (a.lift σ t) :=
  a.synced_eval (fun hm hξ _ hR => (PrimitivesAPI.gauge hm hξ).sing_turn hR σ) hr t

lemma scaledPower_synced {J : Type} [Fintype J] {F : PBun Y J}
    {T : Bool → ℝ → MSym 3 (Idx Pol) J}
    {r} (hr : r ≤ 0.9)
    (h : ∀ σ, Synced r (a.bundle Pol) F (T σ t))
    {N : ℝ} (hN : N ≠ 0) :
    Synced r F F (qsum (a.scaledPower T N) t) := by
  have g (σ) : Synced r F F (a.shade T σ t) := by
    intro i j z ho hz
    rw [shade, shade, Matrix.mul_smul, Matrix.smul_mul,
      a.price_jump σ t (ho.mono (hr.trans (by norm_num)))]
    exact congrArg (_ • ·) ((h σ).mul ((h σ).conjTranspose hr) ho hz)
  intro i j z ho hz
  have e (σ) := g σ (z := (z.1, N⁻¹ • z.2)) ho (smul_ne_zero (inv_ne_zero hN) hz)
  simp only [jumpP_smul, Prod.mk.eta] at e
  simp only [qsum, scaledPower, Fintype.sum_bool, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
  exact congrArg₂ (· + ·) (e true) (e false)

end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

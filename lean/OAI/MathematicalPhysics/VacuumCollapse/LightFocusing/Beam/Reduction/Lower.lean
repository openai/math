module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferBundle
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Field

/-!
# Embedding of legs as lower argument
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.Micro

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

lemma lowerMatrix_enc (x) (e : Leg) (i) :
    (lowerMatrix a x *ᵥ enc e) i = lower a x e i := by
  simp [lowerMatrix, Matrix.mulVec, dotProduct, enc_apply, lower]

lemma lowerMatrix_real (x) : Stat.Rf.RealMatrix (lowerMatrix a x) := by
  intro i j
  simp [lowerMatrix]

variable [PBun.EmbedAPI]

lemma cd_lowerMatrix : ContDiff ℝ ∞ (lowerMatrix a) := by
  have h := (PBun.embed_spec (a.bundle Leg)).cd
  exact contDiff_pi (Φ := fun x i j => Complex.ofReal ((a.bundle Leg).embed x i j))
    |>.mpr fun i => contDiff_pi.mpr fun j =>
      Complex.ofRealCLM.contDiff.comp (h.matrix_elem i j)

lemma per_lowerMatrix : TPer (lowerMatrix a) :=
  fun _ _ => by rw [lowerMatrix, lowerMatrix, (PBun.embed_spec _).per]

lemma aligned_lowerMatrix : Aligned Rad.buffer (a.bundle Leg) (.trivial ..) (lowerMatrix a) := by
  intro i j x hx
  rw [lowerMatrix, lowerMatrix, (PBun.embed_spec _).cross hx]
  classical
  rw [PBun.trivial_cmat, Matrix.one_mul]
  exact Matrix.map_mul (f := Complex.ofRealHom)

lemma small_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x e, ‖e‖ ≤ δ → ‖lower a x e‖ ≤ ε := by
  have h := PBun.embed_spec (a.bundle Leg)
  refine periodic_tube ?_ (lower_zero a) ?_ hε
  · exact (h.cd.continuous.comp continuous_fst).matrix_mulVec
      (coords.continuous.comp continuous_snd)
  · intro x k
    funext e
    rw [lower, h.per]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

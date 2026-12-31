module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Primitives
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# Regularity of free waves
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf

lemma eucl_pos {ξ : V 3} (h : ξ ≠ 0) : 0 < eucl ξ :=
  (norm_pos_iff.mpr h).trans_le (norm_le_eucl ξ)

lemma cd_eucl {ξ : V 3} (h : ξ ≠ 0) : ContDiffAt ℝ ∞ eucl ξ := by
  unfold eucl
  refine ContDiffAt.sqrt ?_ ?_
  · fun_prop
  · rw [← eucl_sq]; exact pow_ne_zero _ (eucl_pos h).ne'

variable {m : Mat 4 4} {ξ : V 3} (hm : TimeFrame m) (hξ : ξ ≠ 0)
include hm hξ

lemma cd_pwLeg (σ v) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => pwLeg z.1 σ z.2 v) (m, ξ) := by
  poly_fam [F.normal]
  exact F.cd_normal σ contDiffAt_fst contDiffAt_snd hm hξ

lemma cd_pwSpin (σ v) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => pwSpin z.1 σ z.2 v) (m, ξ) := by
  poly_fam [F.size, F.normal]
  · exact F.cd_size σ contDiffAt_fst contDiffAt_snd hm hξ
  · exact F.cd_normal σ contDiffAt_fst contDiffAt_snd hm hξ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

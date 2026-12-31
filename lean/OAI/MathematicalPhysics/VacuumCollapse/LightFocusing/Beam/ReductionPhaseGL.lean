module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Spatial changes of basis for phase quantities
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave Reduction SmoothBranching.Stat.Rf
open SmoothBranching.Stat.Rf.F (root phi size normal raised)

namespace Reduction

lemma metric_mul (m B : Mat 4 4) : F.metric (m * B) = pull (F.metric m) B :=
  pull_mul ..

open SmoothBranching.Bichar

variable {m : Mat 4 4} {B : Mat 3 3} (hm : TimeFrame m) (hB : B.det ≠ 0)
include hm hB

lemma root_mul_block (σ : Bool) (ξ : V 3) :
    root (m * block B) σ (Bᵀ *ᵥ ξ) = pull₁ (block B) (root m σ ξ) := by
  have h := F.sliced (frame_mul_block hm hB)
  have wf : WaveFrame (F.metric (m * block B)) (F.metric m) (block B) := by
    refine ⟨h, F.sliced hm, ⟨1, one_pos, by rw [metric_mul, one_smul]⟩, ?_⟩
    obtain ⟨v, hv⟩ := h.good.exists_time
    exact ⟨v, hv, by rw [block_mulVec]; exact hv.2⟩
  have hw (p : V 3) : wav (F.metric (m * block B)) (Bᵀ *ᵥ p) =
      (block B)ᵀ *ᵥ wav (F.metric m) p := by
    have hb : WaveFrame.back (F.metric m) (block B) p = Bᵀ *ᵥ p := by
      rw [WaveFrame.back, ← block_transpose, block_mulVec, sp_tx, sp_wav]
    rw [← hb, wf.wav_back]
  rw [F.pull₁_eq]
  cases σ
  · change -wav _ (-(_ *ᵥ ξ)) = _ *ᵥ (-wav _ (-ξ))
    rw [← Matrix.mulVec_neg, hw, Matrix.mulVec_neg]
  · exact hw ξ

lemma raised_mul_block (σ : Bool) (ξ : V 3) :
    block B *ᵥ raised (m * block B) σ (Bᵀ *ᵥ ξ) = raised m σ ξ := by
  rw [F.raised, root_mul_block hm hB, metric_mul, F.pull₁_eq,
    raise_pull _ (by rwa [block_det])]
  rfl

lemma phi_mul_block (σ : Bool) (ξ : V 3) :
    phi (m * block B) σ (Bᵀ *ᵥ ξ) = phi m σ ξ := by
  rw [F.phi, root_mul_block hm hB, pull₁_block_zero]; rfl

private lemma pull_root_mul_block (σ : Bool) (ξ : V 3) :
    pull₁ (m * block B)⁻¹ (root (m * block B) σ (Bᵀ *ᵥ ξ)) =
    pull₁ m⁻¹ (root m σ ξ) := by
  rw [root_mul_block hm hB, ← pull₁_mul, Matrix.mul_inv_rev, ← mul_assoc,
    mat_mul_inv (by rwa [block_det]), one_mul]

lemma size_mul_block (σ : Bool) (ξ : V 3) :
    size (m * block B) σ (Bᵀ *ᵥ ξ) = size m σ ξ := by
  rw [F.size, pull_root_mul_block hm hB]; rfl

lemma normal_mul_block (σ : Bool) (ξ : V 3) :
    normal (m * block B) σ (Bᵀ *ᵥ ξ) = normal m σ ξ := by
  rw [F.normal, pull_root_mul_block hm hB, size_mul_block hm hB]; rfl

end Reduction

namespace Auxiliary

open SmoothBranching.Micro (PS)
variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (z : V 4) (σ : Bool) (η : V 3)

lemma root_eq :
    root (a.e z) σ η = pull₁ (a.P (sp z)) (root (a.m z) σ (a.ξ (sp z) η)) := by
  nth_rw 1 [← a.m_decomp, ← a.ξ_decomp (sp z) η]
  exact root_mul_block (a.m_adapt z).toTimeFrame (a.F_pos (sp z)).ne' ..

lemma phi_eq :
    phi (a.e z) σ η = phi (a.m z) σ (a.ξ (sp z) η) := by
  nth_rw 1 [← a.m_decomp, ← a.ξ_decomp (sp z) η]
  exact phi_mul_block (a.m_adapt z).toTimeFrame (a.F_pos (sp z)).ne' ..

lemma size_eq :
    size (a.e z) σ η = size (a.m z) σ (a.ξ (sp z) η) := by
  nth_rw 1 [← a.m_decomp, ← a.ξ_decomp (sp z) η]
  exact size_mul_block (a.m_adapt z).toTimeFrame (a.F_pos (sp z)).ne' ..

lemma normal_eq :
    normal (a.e z) σ η = normal (a.m z) σ (a.ξ (sp z) η) := by
  nth_rw 1 [← a.m_decomp, ← a.ξ_decomp (sp z) η]
  exact normal_mul_block (a.m_adapt z).toTimeFrame (a.F_pos (sp z)).ne' ..

lemma phase_eq (t : ℝ) (p : PS 3) :
    a.phase σ t p = phi (a.m (tx t p.1)) σ (a.ξ p.1 p.2) := by
  rw [phase, a.phi_eq, sp_tx]

end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

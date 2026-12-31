module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-! # Room test invariance under constant scaling -/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Set Filter Bichar Geometry
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {g : Met} {c s t b : ℝ}

private lemma smul_reg {z} (hc : 0 < c) (h : Regular g z) :
    Regular (c • g) z :=
  ⟨h.cd.const_smul c, h.sliced_near.mono fun _ hy => hy.smul hc⟩

private lemma smul_rays (hc : 0 < c) : rays (c • g) = rays g := by
  unfold rays
  congr 1
  · have h (z) : Regular (c • g) z ↔ Regular g z := by
      refine ⟨fun h => ?_, smul_reg hc⟩
      have h' := smul_reg (inv_pos.mpr hc) h
      rwa [inv_smul_smul₀ hc.ne'] at h'
    simp only [domain, h]
  · funext ⟨s, e⟩
    exact field_conformal (.of_forall fun _ => ⟨_, hc, rfl⟩)

private lemma smul_coneDet {e w} (hc : 0 < c) :
    coneDet (c • g) s e w t = c ^ 2 * coneDet g s e w t := by
  unfold coneDet phaseD ray
  simp only [smul_rays hc, Pi.smul_apply]
  have det (M : Mat 2 2) : c^2 * M.det = (c • M).det := by rw [Matrix.det_smul, Fintype.card_fin]
  rw [det, smul_comm _ c]
  congr 1
  ext
  exact smul_bil _ _ _ _

public lemma SlowExit.smul (h : SlowExit g s t b) (hc : 0 < c) :
    SlowExit (fun p => c • g p) s t b := by
  intro p hp
  obtain ⟨v, hv, r⟩ := h p hp
  exact ⟨v, by rw [Cone.ofSlice_smul hc]; exact hv, r⟩

public lemma Spacious.smul (h : Spacious g s t) (hc : 0 < c) :
    Spacious (fun p => c • g p) s t := by
  change Spacious (c • g) _ _
  intro e th
  obtain ⟨live, mem⟩ := th
  unfold Lives at live
  unfold ray at mem
  rw [smul_rays hc] at live mem
  have h' := h e ⟨live, mem⟩
  simpa only [ConeRise, smul_coneDet hc, ray, smul_rays hc, mul_lt_mul_iff_right₀
    (sq_pos_of_pos hc)] using h'

public lemma RoomAt.smul (h : RoomAt g t b) (hc : 0 < c) :
    RoomAt (fun p => c • g p) t b :=
  ⟨h.pos, h.slow.smul hc, h.first.smul hc, h.second.smul hc⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

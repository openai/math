module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.ReverseAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Damping

/-!
# Reversed damping

Complement to PRS `ReverseAPI` for periodic metrics with the usual baseline
geometry. We also pass frequency damping from D to opposite I. Transfer back
through the chart on the smaller core, then enlarge using that trapped rays
miss the swept collar.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Damping
open _root_.Set _root_.Filter SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Damping.Chamber SmoothBranching.PRS SmoothBranching.PRS.Mirror
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

lemma unD_core {x : V 3} (hx : rad x ≤ 0.112) : unD x ∈ coreD := by
  change rad (unD x) ≤ diskRadius 0.115
  have h : (0:ℝ) < 0.115 := by norm_num
  by_contra! hn
  have hne : unD x ≠ 0 := rad_pos_iff.mp ((diskRadius_pos h).trans hn)
  have he := lt_of_not_ge ((le_ofDisk hne h).not.mpr hn.not_ge)
  rw [← fromD_unD x, rad_fromD hne] at hx
  exact (dual_anti (rad_pos_iff.mpr (ofDisk_eq_zero.not.mpr hne)) h he).not_ge
    (hx.trans (by rw [dual_collar (by constructor <;> norm_num)]; norm_num))

def inverse (z : V 4) := tx (-z 0) (unD (sp z))

lemma inverse_left (z : V 4) : fromD4 (inverse z) = z := by
  simp [inverse, fromD4, fromD_unD]

lemma pull_inverse (g : Fabric) {z} (hz : rad (sp z) ≤ 0.112) :
    gi (face true g) =ᶠ[𝓝 z] (fun y => pull (gd g (inverse y)) (jacmat inverse y)) := by
  have h : ContDiff ℝ ∞ inverse :=
    (contDiff_apply ℝ ℝ 0).neg.tx (cd_unD.comp contDiff_sp)
  have hh : rad (sp (inverse z)) ≤ diskRadius 0.115 := by
    rw [inverse, sp_tx]; exact unD_core hz
  filter_upwards [h.continuous.continuousAt.eventually (near_pull_fromD4 g hh)] with y hy
  rw [hy, inverse_left, ← pull_mul, ← jacmat_comp (cd_fromD4.differentiable (by simp) _)
    (h.differentiable (by simp) _), show fromD4 ∘ inverse = id from funext inverse_left,
    jacmat_id, pull_one]

public theorem Ma.rev [Gear.ZephyrAPI] [Eye.ReverseAPI] [ChangeAPI] {ν : ℝ} {g : Fabric}
    {p : ℕ} (h : Ma ν g) (hb : Base (face true g)) (hc : ContDiffOn ℝ 2 g X)
    (hp : 0 < p) (he : Echo p g) :
    Ma ν (face true g) := by
  have cr : ContDiffOn ℝ 2 (face true g) X := fun _ hx =>
    (contDiffAt_face (by decide) hx
      (hc.contDiffAt (isOpen_X.mem_nhds (turn_mem.mpr hx)))).contDiffWithinAt
  have dr {z} (hz : sp z ∈ coreD) : Regular (gd g) z :=
    h.base.regular_d hc
      (le_trans (show rad (sp z) ≤ diskRadius 0.115 from hz)
        (diskRadius_strictAntiOn (by norm_num) (by norm_num) (by norm_num)).le)
  have ri (z) (hz : sp z ∈ coreI) : Regular (gi (face true g)) z :=
    hb.regular_i cr ((show rad (sp z) ≤ 0.138 from hz).trans (by norm_num))
  have hh : Freq ν (gi (face true g)) {x | rad x ≤ 0.112} := by
    let S : Slice := ⟨unD, fromD, fromD_unD, -1, by simp⟩
    have lift : S.lift = inverse := by funext z; simp [Slice.lift, S, inverse]
    rw [freq_iff_rate]
    refine Slice.rate (S := S) (freq_iff_rate.mp h.d) ?_ (fun _ => unD_core)
      (isCompact_rad_le _)
    intro z hz
    exact ⟨ri _ ((show rad (sp z) ≤ 0.112 from hz).trans (by norm_num)),
      dr (by rw [lift, inverse, sp_tx]; exact unD_core hz),
      cd_unD.contDiffAt.of_le (by decide), cd_fromD.contDiffAt.of_le (by decide),
      by rw [lift]; exact pull_inverse g hz⟩
  refine ⟨hb, ?_, Eye.ReverseAPI.freqD (by rintro (_|_); exact hb; rw [face_face]; exact h.base)
    (fun _ hx => cr.contDiffAt (isOpen_X.mem_nhds hx)) (by rw [face_face]; exact h.i)⟩
  have pos := shift_pos (Int.natCast_pos.mpr hp)
  have per := (he.face true).back .i
  refine hh.of_trapped isCompact_coreI ri pos (funext per) fun s e t =>
    (Gear.ZephyrAPI.inner (by norm_num) pos per isCompact_coreI ri ?_
      (s := s) (fun u _ => t u)).le
  intro z hz hx v hv hn
  rw [grad_dot]
  exact hb.rad_i ⟨hx, (show rad (sp z) ≤ 0.138 from hz).trans (by norm_num)⟩ v hv hn

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Damping

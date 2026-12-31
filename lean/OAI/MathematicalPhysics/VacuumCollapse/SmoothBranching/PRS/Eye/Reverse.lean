module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.ReverseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Block
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong

/-!
# Reverse damping

The transition between disk core and the mirrored chamber reverses time.
But frequency and ray differential bounds work for both directions at once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

noncomputable section

section
open Bichar Cyl Damping Damping.Chamber Mirror

lemma rateD [ChangeAPI] {g : Fabric} {ν : ℝ} {full : Bool} (h : ∀ b, Base (face b g))
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (hi : Rate full ν (gi (face true g)) coreI) : Rate full ν (gd g) coreD := by
  have cg : ContDiffOn ℝ 2 g X := fun _ hx => (hc _ hx).contDiffWithinAt
  have ci : ContDiffOn ℝ 2 (face true g) X := fun _ hx =>
    (contDiffAt_face (by decide) hx (hc _ (turn_mem.mpr hx))).contDiffWithinAt
  let S : Slice := ⟨fromD, unD, unD_fromD, -1, by simp⟩
  have lift : S.lift = fromD4 := by funext z; simp only [Slice.lift, S, neg_one_mul]; rfl
  refine Slice.rate (S := S) hi ?_ (fun _ hx => core_fromD hx) isCompact_coreD
  intro z hz
  change rad (sp z) ≤ diskRadius 0.115 at hz
  constructor
  · exact (show Base g from h false).regular_d cg
      (hz.trans (diskRadius_strictAntiOn (by norm_num) (by norm_num) (by norm_num)).le)
  · apply (h true).regular_i ci
    rw [lift, fromD4, sp_tx]
    exact (core_fromD hz).trans (by norm_num)
  · exact cd_fromD.contDiffAt.of_le (by decide)
  · exact cd_unD.contDiffAt.of_le (by decide)
  · rw [lift]
    exact near_pull_fromD4 g hz

public theorem makeReverse [ChangeAPI] : ReverseAPI where
  freqD h hc hi := freq_iff_rate.mpr (rateD h hc (freq_iff_rate.mp hi))
  calmD h hc hi := calm_iff_rate.mpr (rateD h hc (calm_iff_rate.mp hi))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Eye.makeReverse

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

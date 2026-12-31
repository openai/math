module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Link
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Lay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Detuning at the calibration step

Feed the stencil to the circuit tuner (PRS IV.C).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false

section

open Stab.Port.Control Flight Ultra

lemma regular [Flight.API] : Lay.Regular where
  hit hc hx hy he hit := by
    have law := hc.laws.contact hx.safe.toOK hy.safe.toOK (by simpa only [launch_event] using he) hit
    exact ⟨by simpa using law.between.2, law.before⟩
  stable {_ _ _ b _ _ _} hc hx hd hn := by
    have h := hd.steady le_rfl hc hc.cd
    have hl := h.go hx hn
    have hr : radius ∈ ringSet :=
      ⟨enter_range.2.le.trans (by norm_num [radius]), le_rfl⟩
    have e := (h.crossC hx.safe.toOK b _ hr).tendsto_apply (hl.prodMk (.const _))
    refine ⟨e, ?_⟩
    intro _ _ hu hm
    exact ((h.skyC hx.safe.toOK b _ hu.le).tendsto_apply (hl.prodMk hm)).fst_nhds

public theorem linked [Loop.API] [Signal.API] [Flight.API] : Calib.Link.API where
  make k a m w hk ha hw stencil := by
    choose F hF using fun n => Replay.veil_pow_jet (Signal.loss (w.j n)) (show 2 ≠ 0 by decide)
    let r : Lay.Background := ⟨k, a, w.D, w.j, w.speed, w.M, F, fun n => w.δ n / 2⟩
    have hr : r.OK :=
      { k := hk
        road := ha
        high := fun n => le_trans (by decide) (hw.many n)
        loss := hw.deep
        rate := hw.rate
        speed := fun n => le_trans (by norm_num) (hw.speed_hi n)
        cont := hw.D_cont
        join := hw.D_join
        large := fun n t =>
          le_trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))) (hw.D_large n t)
        δ := fun n => half_pos (hw.δ_pos n) }
    have fades : r.Fades := fun n _ _ _ => hF n _ _
    obtain ⟨p, run⟩ := Lay.run regular hr stencil fades
    choose tol ht cap hc C htest using run.leg
    refine ⟨⟨p.node, p.wage r, fun n => min (w.tol n) (tol n), cap, C⟩,
      run.node, run.wage, fun n => lt_min (hw.tol_pos n) (ht n), hc, run.small, run.clear,
      fun n t s hs hg hT hi => htest n t s _ ?_⟩
    have hp := hs.mono (min_le_right ..)
    exact ⟨hs.regular hg hT, hs.ticks, hs.height,
      hw.air (hs.sim.mono (min_le_left ..)) hg hT, hp.sim.approx_g,
      hp.node, hp.amplitude, fun i h => (hi i h).1, fun i h => (hi i h).2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Circuit.linked

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

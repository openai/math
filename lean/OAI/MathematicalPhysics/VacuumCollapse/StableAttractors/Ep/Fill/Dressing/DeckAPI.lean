module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Deck

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.ScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.ChannelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.FourthExteriorObtain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI

/-!
# Putting the driver to work

Genericity of all background data and success of the solution
host. We gather the inputs to `Deck` here (including the absence of
feedback at the collar).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Tactic.Generic

open ER Ribbon Cyl Set Filter Topology

theorem bare_dock : Usually BareDock := by
  generic e =>
    obtain ⟨_, r, p⟩ := demand% clearance_readPatch
    have : Tide := demand% tide
    have f := demand% stationFIR
    obtain ⟨_, _, m⟩ := Bed.mark.point
    unfold BareDock
    evt [p, m, f.patched] with p m patch
    intro y hy u
    have n : y ∉ readPatch := by
      intro k
      rw [m.start_annulus, le_div_iff₀ m.delta_pos] at hy
      exact (neg_lt_zero.mpr r).not_ge
        ((mul_pos (by norm_num) m.delta_pos).le.trans (hy.trans (p y k).1))
    have h : stationX .inner = (station.law .inner).base := by
      change Frozen.mk (station.law .inner).base.a 0 0 = _
      rw [← patch.lam, ← patch.f]
    rw [h]
    have e : ∀ᶠ z in 𝓝 y, z ∉ readPatch := patch.closed.isOpen_compl.mem_nhds n
    exact ⟨e.mono fun _ hz => (patch.F_off hz _).symm,
      e.mono fun _ hz => (patch.C_off hz _).symm⟩

public theorem underway : Usually Underway := by
  generic e =>
    have : Ladder := demand% ladder
    have t : Tide := demand% tide
    have : WallDay := hasWallDay ((demand% screen_supply) t)
    have : Postage := demand% postage
    have u := (demand% tapeBook) tuned (Ev.all tuned_norm)
    have r := (demand% reels).support u.full.toValid u.center
    have : UReady := ⟨u.full.toValid, r.sound.mono fun h => h.sound⟩
    have : Course := ⟨demand% nominal, demand% bare_dock⟩
    exact ⟨Classical.epsilon_spec ((demand% obtain_winner) deck deploy)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

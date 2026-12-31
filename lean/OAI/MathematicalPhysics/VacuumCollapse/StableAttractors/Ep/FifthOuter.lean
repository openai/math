module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthOuterInput
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk.FifthCloseDressing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk.FifthCloseController -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCloseEndgame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthDeliveryTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantContract -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusCodeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineEngine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI

-- internal

/-!
# Closing in powers

`outerInput`: the conclusion of Part V, passed to Part VI. A solution
and kernel exclusion on a working cylinder. Not yet a global solution.

* Collect the ingredients needed for dressing the low field with
  radiation (`WaveKit`) and the controller calculation (`ControlKit`).
* Select an actuator module P (`deliverP`). With probe module Q,
  this gives an album to emit and a bus reply program.
* Commission the machine. Dress with waves. Verify loop gains.
* Apply the contraction result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open scoped Price Tactic.Generic

open ER

-- begin internal

open Fifth

namespace Desk

theorem waveKit : Usually WaveKit := by
  generic e =>
    have hw := demand% wedges
    have hs := demand% sensorSpace
    refine {
      toLFKit := demand% lfKit
      toQMoves := demand% qMoves
      toSensor := demand% sensor_ok
      geometry := hw.toRims
      lawKit := demand% lawKit
      patch := ?_
      detector := hs.clear
      bus_null := demand% bus_base
      taylor := @(demand% wave_taylor)
    }
    intro x hx
    obtain ⟨δ, hd, _, hm⟩ := ((demand% clear_readPatch) x hx).2
    obtain ⟨_, hh⟩ := hw.geom
    evt [hd, hm, hh]
    have hp := hh.level 20 (levN 20)
    exact hp.subset (((hp.punct x).mp (hm (Metric.mem_closedBall_self hd.le))).1)

theorem controlKit : Usually ControlKit := by
  generic e =>
    refine {
      toSenseQ := demand% senseQ
      toSamplePlan := demand% samplePlan
      toResetKit := demand% resetKit
      toBusCode := demand% bus_code
      geometry := (demand% wedges).toRims
      inverse := demand% inverse
      engine := demand% engine
      acc := accGood.mono
      gear := demand% gears
      lag := probeLag_delay
      var_congr := @(demand% varF_congr)
      slot := ?_
    }
    have := demand% Packet.isChorale
    intro f hf
    have hr : K.Bd 0.01 (K.val ^ (0.01 : ℝ)) := .of_dom .refl
    exact Packet.CPField.grow (Packet.CPField.smul hf hr) (by linarith only)

end Desk

open Desk

-- end internal

/-- There is a solution in powers passing the Outer kernel test. -/
public theorem outerInput : Usually (∃ G : ℋ TenF, OuterInput G) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : ControlKit := demand% controlKit
    have : WaveKit := demand% waveKit
    obtain ⟨P, hp⟩ := demand% deliverP
    have ha : Album.Valid (albumQ + P.album) := by
      refine QMoves.album.add_of_tint hp.album ?_
      evt [QMoves.tint, hp.tint] with hq hp
      intro s hs t ht h
      exact hp t ht (h.symm.trans (hq s hs))
    obtain ⟨M, hm⟩ := (demand% machine_exists) _ ha _ (feedback_ok hp).1 (feedback_ok hp).2
    obtain ⟨W, hW⟩ := dressing _ _ hp hm
    exact close ControlKit.geometry (by price only) (loop hp hm W hW)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

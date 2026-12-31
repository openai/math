module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineEngineDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.Accounts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.Hits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.Feedback -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineBlind -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSpecial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInjAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineStarJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

-- internal

/-!
# Interior engine step theorem

See the contracts in EngineDefs. Corresponds to EHits + EIClose +
EEngine, combined here since we do not need a separate nonlinear solver
before the full feedback iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

-- begin internal

namespace Engine
open scoped Price
open ER Fourth.WTest JetEst

lemma wedge_sub [Epoch] [Lab] : (Fourth.I.wedS 20 0).Sub engineV := by
  rw [Fourth.I.wedS.zero]
  exact ⟨Lab.wedge20, .refl, .refl⟩

theorem slotFacts : Usually SlotFacts := by
  generic e =>
    have : Ladder := demand% ladder
    have : Packet.IsChorale := demand% Packet.isChorale
    refine {
      zero := fun _ => Packet.CPField.zero
      add := fun h => h.add
      smul := fun h hr => (h.smul hr).grow (add_zero _).le
      band := fun h =>
        ((h.band_all le_rfl).restrict View.of_sub_all).mono
          (Nat.le_add_right ..) (by price only) (by price only)
      bd := fun h =>
        ((h.deep_all le_rfl).restrict View.of_sub_all).bd.mono (by price only)
      still := ?_
      shot := ?_
    }
    · have away := demand% axis_clear_not_nearSlot
      intro c f h x hx _
      apply View.Cap.zero.germ
      intro y hy
      exact (h.off_near (away y (hx.of_spot hy).1.axis)).mono fun eq => eq.symm
    · have inj := demand% injectSpec
      have : Lab := demand% Lab.usually
      intro c u hu
      exact (inj.slot Weight.zero ((hu.restrict wedge_sub).mono
        (Nat.zero_le _) (by price only) le_rfl)).grow (by price only)

theorem ingredients : Usually Box := by
  generic e =>
    have : Lab := demand% Lab.usually
    exact {
      inv := demand% inverse
      special := demand% special
      cross := (demand% cross_bounds 1 one_pos).work
      slot := demand% slotFacts
      hits := demand% hits
      feedback := demand% feedback
      reg := Lab.reg20
      work := Lab.inside
      radius := (demand% bendZones).margin.1.mono fun h => h.1
    }

end Engine

-- end internal

open Engine -- internal

/-- Interior response after one step; in particular stability of
  `accGood` with a gain on the nonlinear correction. -/
public theorem engine : Usually (∀ x : ℝ, eps0 ≤ x → x ≤ 0.05 → EngineKit x) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Box := demand% ingredients
    exact accounts

public theorem accGood.mono [Epoch] {x y : ℝ} {f : ℋ ER.TenF} (h : accGood x f)
    (le : x ≤ y) : accGood y f := /-impl-/ by
  obtain ⟨s, hs, hb, hr⟩ := h
  exact ⟨s, hs, hb.widen le, hr.widen le⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

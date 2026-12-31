module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Dock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstStep -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstKeel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- internal

/-!
# Nominal dock certificate

Assembly for EClip.5, PLine.

* `Step` at step size zero gives the equation and flash comparison
  (and provides the jet match).
* Amplitude/profile estimates for beam and spark via `Pitch`, `Keel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance Price Tactic.Generic

-- begin internal

open Packet Coal ER Fifth
open scoped Accelerate

private theorem moored [Epoch] [Ladder] [Coal.Loom] [Coast] {i : ℋ BID} (hi : Born i) :
    Known (birth i) 0 (baseBeam i) (spark i) (-10 * theta) := by
  have h := nominal_fuel hi
  refine h.known (j := 0) (r := 0) (e := 20 * theta) (Ev.all rfl) (by price only) ?_ ?_ ?_
  · evt []
    funext x
    simp only [stamp, step, zero_smul, add_zero]
    rfl
  · evt []
    funext x
    simp only [Function.comp_apply, stamp, step, zero_smul, add_zero]
    rfl
  · intro t ht y hy
    let d := h.hour ht
    refine ⟨hy, by price only, le_rfl, by dominance only, ?_⟩
    have near : Adjacent (d.Y y) := Coast.near (d.about hy).bay
    have g : Ev (metric 0 = g0) := Ev.all (add_zero _)
    constructor
    · intro w hw
      simp only [stamp, step, zero_smul, add_zero]
      apply Scale.bd_iff_dom.mpr
      refine ((near.gap w hw).dom.trans (by dominance only)).congr ?_
      evt [g]; rw [g]; rfl
    · intro w
      simp only [stamp, step, zero_smul, add_zero]
      evt [near.a] with a
      change pds w (frozenStar.a + 0) _ = _
      rw [add_zero, pds_congr w a]; rfl
    · evt [near.f, near.lam] with f l
      intro _
      change hearth.fr.f _ = _ ∧ hearth.fr.lam _ = _
      simp [frozen, f, l]

-- end internal

theorem dock : Usually Dock := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have lm := demand% loom
    have : Coal.Loom := lm
    have : Coast := demand% coast
    constructor
    · intro i hi t ht
      exact Roll.mono ((nominal_fuel hi).hour ht).flame_pitch.tone (by dominance only)
    · exact fun hi => moored hi
    · exact fun hi => spark_cp hi (by price only)
    · exact fun {_} _ => Ev.all (fun x => spark_slot _ x)
    · exact demand% hearth_echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

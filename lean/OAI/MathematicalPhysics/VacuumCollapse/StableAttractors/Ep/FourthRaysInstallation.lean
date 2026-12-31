module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysGoodDelivery
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DuctRegions -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowDamp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineLowBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Propagation on installed ducts

The settings after tuning, damping and auxiliary coefficients on
the ducts of the low metric meet the hypotheses of the propagator
calculus. See `DeliveryAPI`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price Tactic.Generic VDom

-- begin internal

section
variable [Epoch] {p : ℋ Port}

lemma thin [GoodDucts] [Ladder] (hp : Ev (board.HasOut p)) (i : ℋ ℤ) :
    ¬ K.Lo 0 (duct p i).radius := by
  vdom [(GoodDucts.good i hp).radius_bd]

open ER

lemma condition [LowBook] (h : Fill.Fixtures .interior) (x : ℋ (X 4)) (hx : Ev (x ∈ Cyl.tube 1)) :
    ordinary.Dom (Action.conditioning (g0 x) (Region.interior.norms x)) 1 := by
  obtain ⟨C, hC⟩ := LowBook.size
  obtain ⟨D, hD⟩ := h.inv
  have size : Ev (0 ≤ temporalSize (unpack (g0 x)) ∧ temporalSize (unpack (g0 x)) ≤ C) :=
    hC.mono fun hC => ⟨by unfold temporalSize Mat.lapse; positivity, hC x⟩
  unfold Action.conditioning
  vdom [size, (h.norms.low x).val, hx.mp (hD.mono fun hD => hD x)]

end

-- end internal

public theorem goodDelivery : Usually GoodDelivery := /-impl-/ by
  generic e =>
    have : GoodDucts := demand% goodDucts
    have : DuctRegions := demand% ductRegions
    have : Designed := demand% designed
    have : Ladder := demand% ladder
    refine ⟨?_, fun i hp => thin hp i⟩
    intro p i hp
    have cl := (GoodDucts.good i hp).clear
    have zone (q : ℋ (X 4)) (hq : Duct.Here (duct p i) q) :
        Ev ((duct p i).emb q ∈ work 55) := by
      have ins : Duct.Inside (duct p i) ((duct p i).emb q) := (cl.halo hq (by vdom)).1
      evt [(DuctRegions.geo i hp).work ins, (demand% rims).deltaPos] with mem pos
      exact ⟨mem.1, mem.2.trans (by price only [pos])⟩
    have tube (q : ℋ (X 4)) (hq : Duct.Here (duct p i) q) :=
      (zone q hq).mono fun h => h.1
    have law := demand% tunedFIR
    refine ⟨cl, ?_, by vdom [thin hp i], ?_,
      fun _ => law.now.mono fun h => h.z _, ?_, ?_⟩
    · vdom [DuctRegions.duration i hp, cl.stop, K.log_mag]
    · have : LowBook := demand% lowBook
      have fix := ((demand% Fill.climate).temper .interior).toFixtures
      refine ⟨_, fun q hq => ⟨Ev.and ?_ ((fix.norms.low _).uc 1 le_top),
        condition fix _ (tube q hq)⟩⟩
      evt [zone q hq, demand% low_damped] with h d
      exact (d _ h).2
    · intro q hq
      refine (law.a_ord _ (tube q hq)).prodMk ?_
      have z : K.g.Dom (frozenStar.C g0 ((duct p i).emb q)) (1 * K.val ^ (-50 * theta)) :=
        ((demand% low_nominal).2.1 _ (zone q hq)).val
      vdom [z]
    · intro q hq
      have pos : 0 ≤ 0.81 * a := by price only
      constructor
      · simpa only [Real.rpow_zero] using (law.a.widen pos).set_sym pos _ (tube q hq)
      · simpa only [Real.rpow_zero] using
          (law.f.band (n := 0) (b := 0)).all_sym pos ((duct p i).emb q)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

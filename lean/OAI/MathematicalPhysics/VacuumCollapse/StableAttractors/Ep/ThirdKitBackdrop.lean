module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.MetricCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Metric convergence and periodicity for wire planning
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

/-- Third-order convergence of extended inner metrics; periodicity on
both stations (the hyperstation and its limit). -/
public class Backdrop [Epoch] : Prop where
  metric : Transmit.MetricCv stationI flatI
  periodic : Ev (∀ j, Function.Periodic stationI (X.cons (mark j) 0))
  flat_periodic (j) : Function.Periodic flatI (X.cons (mark j) 0)

public theorem backdrop : Usually Backdrop := /-impl-/ by
  generic[6] ep =>
    have gd := demand% flatStation_good
    have gp := demand% flatStation_period
    have : StationBounds := demand% station_bounds
    have hr := demand% ready
    have h3 : 3 ≤ Station.farLevel cfg := by
      cases hr
      unfold Station.farLevel
      omega
    have gw := StationBounds.flat_good
    have geo := gd.bg.geometry.geo
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨C, h⟩ := StationBounds.wide_regular .inner
      exact h.mono fun hc => ⟨_, hc⟩
    · exact CoreModel.wide_regular gw geo.pos geo.periodic (by omega) .inner
    · intro x y h
      exact (StationBounds.wide_cv .inner x y h).lower (by exact_mod_cast h3)
    · evt [(demand% station_good), (demand% station_period), StationBounds.good] with g p w
      have ge := g.bg.geometry.geo
      have hp := CoreModel.wide_periodic w ge.pos ge.periodic .inner
      rw [p] at hp
      exact fun j => hp.int_mul j
    · have hp := CoreModel.wide_periodic gw geo.pos geo.periodic .inner
      rw [gp] at hp
      exact fun j => hp.int_mul j

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

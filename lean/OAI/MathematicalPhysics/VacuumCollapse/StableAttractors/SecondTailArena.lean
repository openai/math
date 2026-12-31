module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull

/-!
# Base in aligned coordinates

For focused constructions, the actual tensor field on the deck is
the packed pullback. We include the exact unit-scale acceleration
equation there, with pulled frozen settings.

Interface by restriction from the tube.
the equation on the full tube and decay after dressing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

section
namespace Aug.Play

open ER Cyl Tail Set

/-- Echo symmetry carries to the aligned wave-operator data,
and hence also to the inputs on the pulled metric. -/
theorem periodic_ice {c : Source.Config} {p : Play c}
    (hs : p.Valid) (hp : p.Settings) (h : p.Solves) :
    Cyl.Periodic p.ice.data p.L ∧ Cyl.Periodic (p.ice.input p.pull) p.L := /-impl-/ by
  have echo := h.charts.phi_shift_one
  have lab : FrozenLink univ p.L p.frozen p.frozen :=
    (hp.periodic.rep_link 0 hs.pos).freeze (Match.of_eq (funext h.periodic.g))
  have e : FrozenLink univ p.L p.ice p.ice := by
    refine ⟨Match.of_eq ?_, Match.of_eq ?_, Match.of_eq ?_⟩
    · exact (shift_pullAux echo _).trans (congrArg _ lab.a.shift_eq)
    · funext x
      change p.frozen.lam (p.phi _) = _
      rw [echo]
      exact congrFun lab.lam.shift_eq _
    · exact (shift_pullTen echo _).trans (congrArg _ lab.f.shift_eq)
  have g : Match univ p.L p.pull p.pull :=
    Match.of_eq (funext h.pull_periodic)
  exact ⟨congrFun e.data.shift_eq, congrFun (e.input g).shift_eq⟩

end Aug.Play
end

namespace Station.Deck

open ER Set Aug Wedge Tail Filter Topology

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}
    (h : s.Deck D)
include h

theorem pull : ClassicalWSmooth D univ 1 (Source.m s.v) s.orbit.pull := /-impl-/ by
  obtain ⟨_, hs⟩ := h.nest.sturdy
  exact (Pull.dressed h).1.classic hs Past.univ (Envelope.one _ (le_refl _) _)

-- Common deck signature; periodicity alone doesn't need readiness. -- internal

set_option linter.unusedSectionVars false in -- internal
theorem pull_periodic : Cyl.Periodic s.orbit.pull s.L := /-impl-/
  h.good.solves.pull_periodic

theorem temporal {x} (hx : x ∈ D.wedge) : Temporal (ER.tensor s.orbit.pull x) := /-impl-/
  (h.good.solves.pull_temporal hx.1.1).temporal

/-- Ambiently smooth and temporal on a neighborhood through the
wedge boundary, off axis. -/
theorem temporalAt :
    D.wedge ∩ D.punct ⊆ interior {x | TemporalAt ⊤ (ER.tensor s.orbit.pull) x} := /-impl-/ by
  intro z hz
  have hs : ∀ᶠ y in 𝓝 z, CAt ⊤ (ER.tensor s.orbit.pull) y :=
    ((h.phi _ trivial).continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp (h.lab ⟨z, hz, rfl⟩))).mono fun _ hy =>
        cAt_tensor_iff.mpr (cAt_pullTen (h.phi _ trivial) hy)
  have ht := TemporalAt.of_symm hs.self_of_nhds (h.temporal hz.1)
    (.of_forall fun _ => unpack_symm _)
  exact mem_interior_iff_mem_nhds.mpr ((hs.and ht.eventually_temporal.eventually_nhds).mono
    fun _ hh => ⟨hh.1, hh.2⟩)

theorem pull_smooth : COn ⊤ s.orbit.pull (D.wedge ∩ D.punct) := /-impl-/
  fun _ hz => cAt_tensor_iff.mp (interior_subset (h.temporalAt hz)).smooth

theorem ice : COn ⊤ s.orbit.ice.data D.wedge := /-impl-/
  fun _ hz => h.full_ice _ hz.1.1

theorem ice_a : COn ⊤ s.orbit.ice.a D.wedge := /-impl-/
  fun _ hz => (h.tube_ice hz.1.1).1

theorem ice_periodic : Cyl.Periodic s.orbit.ice.data s.L := /-impl-/
  (Play.periodic_ice h.good.host.stage h.good.host.settings h.good.solves).1

/-- Pulled frozen acceleration equation on the wedge. -/
theorem wave : EqOn (s.orbit.ice.F s.orbit.pull) 0 D.wedge := /-impl-/
  fun _ hz => (h.tube_ice hz.1.1).2.2

end Station.Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

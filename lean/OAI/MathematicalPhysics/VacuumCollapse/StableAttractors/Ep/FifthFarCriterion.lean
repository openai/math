module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Path
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarWire -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI

-- internal

/-!
# Unwanted frequencies cannot travel for too long (Far.3)

Facade for purification.  The proof of `pathCriterion` combines:

* Cruise: relative transfer and reduction by redshift;
* Current: duct transport estimates and low-frequency trap;
* Wire: the filter on unit-level paths.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped EvRW

open Purify

-- begin internal

private theorem Sea.season : Usually Sea.Season := by
  filter_upwards [FarGeo.setUp, lowBook, rims,
    Scan.capture, Scan.rates, Scan.knots, Scan.scanner,
    station_good, station_period, ready] with e s low rims c rates k scan g p r
  refine ⟨s, low, rims, c, rates, k, scan, ?_⟩
  intro l i
  evt [g, p] with h p
  have z : station.mark.z (printTime l + mark i) = station.mark.z (printTime l) := by
    unfold mark
    rw [← p]
    exact h.geo.mark.periodic_z.int_mul i _
  change station.orbit.ray (printTime l) + X.cons (mark i) 0 = _
  rw [← h.mark_ray]
  simp [Cyl.Mark.x, z, Ray.event, ← X.cons_add]

-- end internal

/-- The path criterion in either test (coarse or fine). -/
theorem pathCriterion : Usually (
    ∀ Ω : ℋ (Set (X 4)), Ev (Ω ⊆ work 30) →
    ∀ (M : ℝ) (m : Test), Game.PathCriterion ⟨K, carrier, ER.tensor g0, Ω, M⟩ m) := /-impl-/ by
  filter_upwards [ladder, Sea.season] with e l s
  intro Ω sub M m
  let : Sea.Match := ⟨Ω, sub, M, m⟩
  exact Sea.criterion Sea.tracks Sea.trap Sea.central

/-- For each charge, exact nullity or quantitative non-nullity
on its allowed set in the work region as needed (in fact globally). -/
theorem grad_dichotomy : Usually (
    ∀ q : ℋ Far.Charge,
      (∀ x : ℋ (X 4), Ev (x ∈ work 30) → K.Allowed carrier q x →
        Ev ((ER.tensor g0 x).inv.bil (carrier.grad q x) (carrier.grad q x) = 0)) ∨
      (∀ x : ℋ (X 4), Ev (x ∈ work 30) → K.Allowed carrier q x →
        K.Lo 2 ((ER.tensor g0 x).inv.bil (carrier.grad q x) (carrier.grad q x)))) := /-impl-/ by
  filter_upwards [ladder, FarGeo.setUp] with e l s
  intro q
  rcases split_charge q with e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> evrw [e]
  · left; intro x _ _; evt []; simp [FarGeo.grad_lf]
  · left; exact fun _ _ => FarGeo.harm_null
  · right; exact fun _ _ => FarGeo.mixed_gap

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

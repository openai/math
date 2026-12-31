module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTests
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoles

/-!
# Station geometry

Our adaptation of enhanced geometry (V B2.2), apart from the
center-line and cone conditions (needed separately at intermediate
stages). No field equations here. A *station* in the construction
will have much more data; here we only keep periodic geometry.

* Use `IsMark` in nearby Cartesian axes for source chart conditions.
* Instead of trapped invariant measure tests, prescribe source and sink
  rates and use `Freq` bounds valid on all segments. See `Rate` (e.g.
  `StationOpt.freq` for the resulting interior `Freq`).
* Use `Reach` for the signals, `Signs` for curvature and witness
  tests (the latter right on the marked ray; see
  `StationGeo.witness` for a witness inside).
* `Persist` for persistence, including a version with weak ray
  comparisons.

Compare `LocalGeo` for what's retained in the end.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

def Mark.orbit (m : Mark) : Orbit := ⟨m.ray, m.v.κ⟩

/-- Small slopes in angular variables keep the Cartesian source chart
adapted to the horizon. -/
def Flat (h : Horizon) :=
  ∀ x, rad x = 1 → ∀ i : Fin 3, |pd i.succ h x| < 0.01

/-- Broadcast of a curvature measurement to a whole later interior
slice, from some point strictly inside H. -/
def Broadcast (g p : GField) (H : Horizon) :=
  ∃ x : X 4, ∃ t : ℝ, kretsch p x ≠ 0 ∧ gap H x < 0 ∧
    ∀ y ∈ tube 1, y 0 = t → Ch g x y

/-- Optical geometry for stations, excluding curvature tests. -/
structure StationOpt (M : ℕ) (α L : ℝ) (g : Pair) (H : Side → Horizon)
    (m : Mark) : Prop where
  pos : 0 < L
  good : Good (4*M) g
  periodic : ∀ s, Periodic (g s) L
  horizon : ∀ s, IsHorizon M s (g s) univ (H s)
  horPeriodic : ∀ s, Periodic (H s) L
  flat : Flat (H .inner)
  mark : IsMark (g .inner) L m
  rates : m.v.Good α
  ns : ∃ S : Orbit, NorthSouth (g .inner) L (H .inner) m.orbit S ∧
    S.κ ∈ Ioo (m.v.κ + 0.002 * m.v.κ ^ 2) (m.v.κ + 0.02 * m.v.κ ^ 2)
  growth : HorGrowth .inner (g .inner) (H .inner) (5 * α * m.v.κ)
  extFreq : Freq (g .outer) (tube 1) (0.001 * m.v.κ) (0.02 * m.v.κ)
  extGrowth : HorGrowth .outer (g .outer) (H .outer) (0.000001 * m.v.κ / M)
  reach : Reach g (H .inner) (H .outer)
  attracts : ∀ s, Attracts s (g s) (H s)
  cert : ∀ s, ∃ f c, Cert (M-10 : ℕ) s (g s) univ (H s) f c ∧ Periodic f L

/-- The geometry required of stations. Tests involving curvature use
physical metric from scale `ell`. -/
structure StationGeo (M : ℕ) (α L : ℝ) (g : Pair) (H : Side → Horizon)
    (m : Mark) : Prop extends StationOpt M α L g H m where
  signs : Signs (phys ell g .inner) m.x
  broadcast : Broadcast (g .inner) (phys ell g .inner) (H .inner)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

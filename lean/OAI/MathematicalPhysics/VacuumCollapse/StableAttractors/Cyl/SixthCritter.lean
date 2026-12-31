module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic

/-!
# Echo/slab geometry in A–C

Here live the two main two-cylinder objects — the limiting periodic
model and the geometry of a single launch tracking that model.
Basic definitions to state echo convergence; see `Local`
for the stronger hypotheses used in proofs.

* Model: use both full cylinders. Launch: use both early slabs.
* `H`: exterior horizon graph in the corresponding geometry, not necessarily
  the very same coordinate surface across launches.
* In the exterior our cylinder descriptions continue across this
  horizon; only through it do we require the physical vacuum equation.
* To compare models and launches, align their rescaled metrics;
  with common log scale, this describes exponential convergence of the
  physical metric to a constant multiple of that of the model
  (errors in scale units).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

/-- Periodic rescaled metric and model horizon. `L` is the echo period
in cylinder times, `c` the rate converting cylinder times to normalized
logarithmic times. -/
structure Model where
  L : ℝ
  c : ℝ
  scl : LogField
  g : Pair
  H : Horizon

/-- A metric on the early slab and its horizon. `D` is the arbitrary
asymptotic scale offset relative to a model. -/
structure Launch where
  scl : LogField
  g : Pair
  H : Horizon
  D : ℝ

def Model.phys (m : Model) : Pair := Cyl.phys m.scl m.g

def Launch.phys (l : Launch) : Pair := Cyl.phys l.scl l.g

/-- Predicate placing points of the exterior on or before the horizon;
true throughout the interior. -/
def Through (H : Horizon) (s : Side) (x : X 4) :=
  s = .outer → 0 ≤ gap H x

/-- Discrete self-similarity and regularity. Vacuum with Λ zero, through horizon. -/
structure DSS (m : Model) (J : ℕ) : Prop where
  pos : 0 < m.L
  scale : GoodScale ⊤ m.L m.c m.scl
  periodic : ∀ s, Periodic (m.g s) m.L
  good : Good J m.g
  horizon : IsHorizon 2 .outer (m.g .outer) univ m.H
  horPeriodic : Periodic m.H m.L
  vacuum : ∀ s, ∀ x ∈ tube 1, Through m.H s x → ric (m.phys s) x = 0

/-- Launch regularity and vacuum (with Λ), through horizon for the latter. -/
structure Sound (l : Launch) (J : ℕ) (Λ : ℝ) : Prop where
  scale : ∀ s, COn ⊤ (l.scl s) (tube 1)
  agree : ∀ x ∈ over, l.scl .inner x = l.scl .outer (cross .inner x)
  good : GoodEarly (J-3 : ℕ) l.g
  horizon : IsHorizon 2 .outer (l.g .outer) (early .outer) l.H
  regular : ∀ s, ∀ x ∈ slab (early s), HAt J (l.g s) x
  vacuum : ∀ s, ∀ x ∈ slab (early s), Through l.H s x →
    ric (l.phys s) x = Λ • l.phys s x

/-- Error in scale units when using a common log scale. -/
def err (m : Model) (l : Launch) (s : Side) : GField :=
  l.g s - Real.exp (2 * l.D) • m.g s

/-- A spacetime `H^J` and classical derivative estimate. -/
structure Bound (J : ℕ) (f : GField) (S : Set (X 4)) (a : ℝ) : Prop where
  regular : HOn J f S
  sob : hNorm J f S ≤ a
  partials : ∀ x ∈ S, ∀ w : List (Fin 4), w.length ≤ J-3 → ‖pds w f x‖ ≤ a

/-- Exponential convergence on both cylinders through the auxiliary
continuation. Use with DSS + Sound. -/
structure Converges (m : Model) (l : Launch) (J : ℕ) : Prop where
  scale : l.scl = m.scl
  decay : ∃ σ > 0, ∃ C : ℝ, ∀ (s : Side) (t : ℝ), Icc t (t+1) ⊆ early s →
    Bound J (err m l s) (slab (Icc t (t+1))) (C * Real.exp (-σ * |t|))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

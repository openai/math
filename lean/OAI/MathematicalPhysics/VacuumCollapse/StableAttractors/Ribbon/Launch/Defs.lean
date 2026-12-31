module

public import Mathlib.Analysis.Complex.Exponential
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift

/-!
# Ruling trajectories (ERibbon.1)

Coordinates:
* Master. Metric G, clock covector T defines a monotonically
  increasing parametrization s (T·dx/ds = 1).
* Comoving. Chart C to master; on the early part this preserves
  the time coordinate, T is dτ, and we have τ = s.

Our label w is full comoving phase at starting time lo: spatial
position, spatial covector (we use the future-pointing lift).
In particular this is the family from which to select 1-parameter
families of rulings as in ERibbon.1.

See `Geometry` for basic properties (including matching the flows in
the two coordinate systems).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

open Filter Topology Set

/-- The ruling trajectory setup. `C` is the early, comoving chart; `mid`
is an auxiliary time, e.g. where we switch charts in the estimates. -/
structure Launch where
  G : X 4 → Mat 4
  T : X 4 → X 4
  C : X 4 → X 4
  lo : ℝ
  mid : ℝ

namespace Launch

open Ray (Phase)

variable (L : Launch)

/-- Physical metric convention. -/
def g (x : X 4) : Mat 4 := Real.exp (-2 * x 0) • L.G x

def moving : X 4 → Mat 4 := pullMetric L.C L.G

/-- Comoving phase. -/
def Z (s : ℝ) (w : Phase 3) : Phase 3 :=
  Ray.flow L.moving 0 L.lo s w

/-- From comoving phase at time `s` to event and full momentum in master.
Includes lifting to full covector _before_ the change of coordinates. -/
def push (s : ℝ) (w : Phase 3) : Phase 4 :=
  let x := Ray.event s w
  (L.C x, (jac L.C x).inv.tp.mv (Ray.momentum L.moving 0 s w))

/-- Clock advance per unit affine time (`G`). -/
def rate (p : Phase 4) : ℝ :=
  L.T p.1 ⬝ᵥ (L.G p.1).inv.mv p.2

def vel (p : Phase 4) : X 4 :=
  (L.rate p)⁻¹ • (L.G p.1).inv.mv p.2

/-- The null Hamiltonian ODE with the clock parametrization. -/
def vf (p : Phase 4) : Phase 4 :=
  (L.vel p, (conn L.G p.1 (L.vel p)).tp.mv p.2)

/-- Master event and full covector. -/
def state (s : ℝ) (w : Phase 3) : Phase 4 :=
  Ode.flow (fun _ => L.vf) L.lo s (L.push L.lo w)

def E (s : ℝ) (w : Phase 3) : X 4 := (L.state s w).1

def N (s : ℝ) (w : Phase 3) : X 4 := (L.state s w).2

/-- Transport coefficient (note physical metric). Use `fderiv` of a linear
map at zero just as a way to bundle it without further imports here. -/
def A (p : Phase 4) : X 4 →L[ℝ] X 4 :=
  - fderiv ℝ (conn L.g p.1 (L.vel p)).mv 0

/-- Physical parallel transport from mid. -/
def B (s : ℝ) (w : Phase 3) : X 4 →L[ℝ] X 4 :=
  Ode.prop (fun s => L.A (L.state s w)) L.mid s

/-- Regular early chart. -/
structure Chart (x : X 4) : Prop where
  smooth : CAt 4 L.C x
  det : (jac L.C x).det ≠ 0
  time : ∀ᶠ y in 𝓝 x, L.C y 0 = y 0
  metric : TemporalAt 3 L.G (L.C x)
  clock : L.T =ᶠ[𝓝 (L.C x)] (fun _ => dtCov)

/-- Realization of the trajectory from `lo` to `s` through the early chart. -/
structure Deep (s : ℝ) (w : Phase 3) : Prop where
  flows : Ray.Flows L.moving 0 L.lo s w
  chart : ∀ r ∈ uIcc L.lo s, L.Chart (Ray.event r (L.Z r w))

structure Ready (p : Phase 4) : Prop where
  metric : MetricAt 3 L.G p.1
  oriented : Oriented (L.G p.1) (L.T p.1)
  clock : CAt 2 L.T p.1
  rate : 0 < L.rate p

/-- Realization from `lo` to `s` in master. Only the launch itself requires
the early chart. -/
structure Runs (s : ℝ) (w : Phase 3) : Prop where
  chart : L.Chart (Ray.event L.lo w)
  nz : w.2 ≠ 0
  flows : Ode.Flows (fun _ => L.vf) L.lo s (L.push L.lo w)
  ready : ∀ r ∈ uIcc L.lo s, L.Ready (L.state r w)

end Launch

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

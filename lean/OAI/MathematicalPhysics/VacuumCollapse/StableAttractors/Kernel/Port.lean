module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondConicBase
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ports, readings, emissions

[V] I1. A port is an event in the interior cylinder, with a direction
on its sky (normal sky frame). We allow arbitrary nonzero vectors as
sky parameters, projecting them radially everywhere. Through §I-K,
ports, readings, kernels etc. use the **aligned** coordinates; tensor
fields, e.g. inputs to `reading`, are pulled accordingly.

Conventions (cf. `Second.Axis`):

* `l` future-directed, `q` past null covector. `rate` is minus the metric
  variation of the Hamiltonian, i.e. the rate of change along the ray
  (with respect to coordinate time) for the variation of an eikonal.
* At the port, `q` takes value 1 on the sky-frame time vector, which has
  time component 1 and squared length `-N²` for lapse `N`. This differs
  from [V] I1: here we divide both `q` and `l` by the port lapse. The
  reading thus also divides by that lapse.
* We superpose emission with a profile `Z` along a normal vertex segment,
  using sky measure times **coordinate** dt. Thus our elementary emission
  corresponds to `N` times theirs ([V] I1.2), and the quantity
  `(q ⊗ q) / (time component of l)` is `1/N` times theirs; hence our
  normalization factor `N²`. This targets leading packet stress
  `Z (q ⊗ q) / r²` in vertex polar coordinates (our conformal frame and
  corresponding radius).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil MeasureTheory

abbrev Port := Pt × X 3

namespace Port

abbrev time (p : Port) := p.1 0

def shift (u : ℝ) (p : Port) : Port := (p.1 + X.cons u 0, p.2)

def unit (p : Port) : Port := (p.1, ang p.2)

def onAxis (a : Axis) (x : Pt) : Port := (a.pos (x 0), X.tail x)

variable (G : Pt → Mat 4)

/-- Ray location at time `t`. -/
def hit (p : Port) (t : ℝ) : Pt := Sky.hit G p.1 (ang p.2) t

def q (p : Port) (t : ℝ) : Pt := Sky.q G p.1 (ang p.2) t

def l (p : Port) (t : ℝ) : Pt := -(G (p.hit G t)).inv.mv (p.q G t)

end Port

variable (G : Pt → Mat 4)

/-- Rate for phase variation. -/
def rate (w : TenF) (p : Port) (t : ℝ) : ℝ :=
  -(tensor w (p.hit G t)).bil (p.l G t) (p.l G t) / (2 * p.l G t 0)

/-- Incoming reading at a port: integration from zero value in aligned
coordinates at the past tail. -/
def reading (w : TenF) (p : Port) : ℝ :=
  ∫ t in Set.Iic p.time, rate G w p t

/-- Emission stress density per ray time: the stress distribution
(in coordinate volume) is this times the point source in space. -/
def emission (p : Port) (t : ℝ) : Ten ℝ :=
  let vol := Real.sqrt |(G (p.hit G t)).det|
  let s := (G p.1).lapse ^ 2 * Real.exp (2 * (t - p.time)) / (p.l G t 0 * vol)
  s • pack (fun i j => p.q G t i * p.q G t j)

/-- Emission packet for a beam, as an explicit field off the vertex
segment (and considered on the wedge). Width w denotes the label patch
in use; Z should be supported somewhat inside. -/
def packet (b : Beam) (w : ℝ) (Z : Pt → ℝ) (y : Pt) : Ten ℝ := by
  classical
  let x := b.dec y
  exact if y ∈ b.punct G w ∧ x 0 < y 0 then
    (Z x / Conic.jacFire b.a G x (y 0)) • emission G (.onAxis b.a x) (y 0)
  else 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutSetup
import OAI.MathematicalPhysics.NewtonianGravity.One.FlightSpec

/-!
# Remoteness request (Paper I)

The isolated installation goes to (or from) a distant apocenter on
an elliptic-hyperbolic end. We may request these apocenters arbitrarily
distant, as a function of bounds on end geometry. We must make this
request **before** choosing the accesses.

Here we define the request. The geometric bound diagnoses, in particular,
binary quality and outer radial speed in isolated triple units. To
satisfy §K after returning to the physical system, we combine:

* this bound;
* bounds on triple units and exterior data/count scales;
* §K's cutoff resulting from all these bounds.

For the second, we already have the layout cap; we include slack in
using it. Thus we needn't know the actual access patches or even the
actual (possibly posed and perturbed) layouts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Set
open Three (Knobs)

variable (P : Problem) (k : Knobs)

namespace Far

/-- §K cutoff. Opaque so the request can be understood/used independently
of the flight API. -/
def cutoff (j : ℝ) : ℝ :=
  select fun R => 1 ≤ R ∧ ∀ S, ∃ C, K.Range P.t P.D.d j R S C

@[expose] section

def unitsBox : Set Triple.Scale :=
  let b := 2 * P.layoutCap k
  Icc b⁻¹ b ×ˢ Icc b⁻¹ b

/-- Bound allowing to transform quality-`H` launch data to full units
with §K parameters `j` and `cutoff P j`. -/
structure Enough (H j : ℝ) : Prop where
  large : 4 * P.layoutCap k ≤ j
  mass (i) : P.m i ∈ Ioo j⁻¹ j
  vel (u) (hu : u ∈ unitsBox P k) :
    u.vel ∈ Icc (j⁻¹ * H) (j / H)
  pos (u) (hu : u ∈ unitsBox P k) :
    u.pos ∈ Icc (j⁻¹ * H) (j / H)
  angular (u) (hu : u ∈ unitsBox P k) :
    j⁻¹ * H ≤ u.pos * u.vel
  binding (u) (hu : u ∈ unitsBox P k) :
    j⁻¹ * H ≤ u.pos * u.vel ^ 2

def boost (H : ℝ) := select (Enough P k H)

end
end Far

/-- Minimum distance as a function of end geometry bound `H > 1`. -/
@[expose]
def farRule (H : ℝ) : ℝ :=
  let j := Far.boost P k H
  j * Far.cutoff P j

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem

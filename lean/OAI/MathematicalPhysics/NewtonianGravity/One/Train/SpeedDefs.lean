module

public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Frames

/-!
# Ray, speed and orbital scale of the straight flight

These definitions relate the sticking data and traveler velocity to the
labels in the three-body escape test. We ignore exterior potential energies
for the straight prediction; thus the energy to be divided between binary
and split relative motion is total energy less sticking kinetic energy.

`v` is always traveler velocity minus station velocity, not time-reversed.
`ray` points along positive outer Jacobi *position* at infinity.
`speed` is the modulus in outer mass-Jacobi velocity, using local triple units.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Train

variable {ι κ : Type} {d : ℕ}

/-- Ray, `sgn` equal to 1 at departure and -1 at arrival. -/
def ray (i : Option κ) (sgn : ℝ) (v : V d) : V d :=
  (sgn * sign i) • unitDir v

variable [Fintype κ] (T : Train ι κ) (m : Mass ι) (i : Option κ) (y : Y κ d) (e : ℝ)

/-- Units normalizing triple mass to 1 and energy to -1/2. -/
def units : Triple.Scale :=
  let s := Y.joined (T.sep m) i
  (s i, Real.sqrt (2 * (Y.kinetic s y - e) / s i))

def speedCoeff : ℝ :=
  Real.sqrt (Y.red (T.sep m) i) / (T.units m i y e).vel

def speed (v : V d) : ℝ :=
  T.speedCoeff m i y e * ‖v‖

/-- Binary binding energy (positive). -/
def bind (v : V d) : ℝ :=
  Y.kinetic (T.sep m) (Y.split (T.sep m) i y 0 v) - e

/-- Circular binary angular momentum magnitude at this energy. -/
def circ (v : V d) : ℝ :=
  Kepler.action (T.k m) (-T.bind m i y e v)

end OAI.MathematicalPhysics.NewtonianGravity.One.Train

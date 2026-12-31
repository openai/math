module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs

/-!
# N-body levels and measures

Definitions for Paper I §1.1. A `Level d` specifies the setting (centered or laboratory),
which integrals to prescribe (none, just energy, or energy and angular momentum), and
their prescribed values.

Lab Liouville volume in our `Phase` coordinates is `volume` times the constant `m.scaling d`
because we use velocities, not momenta. The centered case means we also prescribe zero
center of mass and center velocity, in canonical normalization (`m.com`, scaled by square
root of total mass). This is equivalent to using center-free Jacobi coordinates, since the
center coordinate `m.com` already splits off a standard symplectic factor.

For `m : Mass ι` and `l : Level d`:

* `m.integrals l`: constraints. These need not be first integrals off-level (center drift).
* `m.locus l`: regular part of the level.
* `m.vol l`: conditional Liouville volume on `m.locus l`, as a measure on `Phase ι d`.

The manuscript's listed volumes are those with `l.Valid (Fintype.card ι)`; also assume masses
positive, at least two bodies, and dimension two or three (as needed separately).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory
open scoped ENNReal

/-- The six kinds of volume, with levels prescribed. Last three are centered. -/
inductive Level (d : ℕ)
  | lab
  | labEnergy (E : ℝ)
  | labJoint (E : ℝ) (J : Biv d)
  | centered
  | energy (E : ℝ)
  | joint (E : ℝ) (J : Biv d)

/-- Full constraint space: canonical center variables, energy and angular momentum. -/
abbrev Trunk (d : ℕ) := (V d × V d) × ℝ × Biv d

namespace Level

variable {d : ℕ}

def isLab : Level d → Bool
  | lab | labEnergy _ | labJoint .. => true
  | _ => false

def isJoint : Level d → Bool
  | labJoint .. | joint .. => true
  | _ => false

/-- Paper I lists joint levels only for 3+ bodies. Does not include standing assumptions
(e.g. at least two bodies). -/
def Valid (l : Level d) (N : ℕ) : Prop :=
  match l with
  | labJoint .. | joint .. => 3 ≤ N
  | _ => True

def reverse : Level d → Level d
  | labJoint E J => labJoint E (-J)
  | joint E J => joint E (-J)
  | l => l

def rotate (R : V d →L[ℝ] V d) : Level d → Level d
  | labJoint E J => labJoint E (wedgeMap R J)
  | joint E J => joint E (wedgeMap R J)
  | l => l

def scale (a : ℝ) : Level d → Level d
  | labEnergy E => labEnergy (E / a ^ 2)
  | labJoint E J => labJoint (E / a ^ 2) (a • J)
  | energy E => energy (E / a ^ 2)
  | joint E J => joint (E / a ^ 2) (a • J)
  | l => l

-- Bundle the instances on constraint target spaces (for use when the kind of level is
-- not specified).
structure Space where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℝ carrier]
  [measureSpace : MeasureSpace carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]
  [borelSpace : BorelSpace carrier]
  [isAddHaarMeasure : Measure.IsAddHaarMeasure (volume : Measure carrier)]

attribute [instance] Space.normedAddCommGroup Space.normedSpace Space.measureSpace
  Space.finiteDimensional Space.borelSpace Space.isAddHaarMeasure

set_option synthInstance.maxSize 512 in
abbrev space : Level d → Space
  | lab => ⟨Fin 0 → ℝ⟩
  | labEnergy _ => ⟨ℝ⟩
  | labJoint .. => ⟨ℝ × Biv d⟩
  | centered => ⟨V d × V d⟩
  | energy _ => ⟨(V d × V d) × ℝ⟩
  | joint .. => ⟨Trunk d⟩

/-- Target space of the level constraints. Empty product for `.lab`. -/
abbrev Target (l : Level d) := l.space.carrier

/-- Prescribed values. -/
def value : (l : Level d) → l.Target
  | lab => 0
  | labEnergy E => E
  | labJoint E J => (E, J)
  | centered => 0
  | energy E => (0, E)
  | joint E J => (0, E, J)

open ContinuousLinearMap in
def proj : (l : Level d) → Trunk d →L[ℝ] l.Target
  | lab => 0
  | labEnergy _ => (fst ..).comp (snd ..)
  | labJoint .. => snd ..
  | centered => fst ..
  | energy _ => ContinuousLinearMap.prod (fst ..) ((fst ..).comp (snd ..))
  | joint .. => 1

end Level

namespace Mass

variable {ι : Type} [Fintype ι] {d : ℕ} (m : Mass ι)

def HJ (z : Phase ι d) : ℝ × Biv d :=
  (m.H z, m.J z)

def trunk (z : Phase ι d) : Trunk d :=
  (m.com z, m.H z, m.J z)

def scaling (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, m i ^ d)

variable (l : Level d)

def integrals : Phase ι d → l.Target :=
  l.proj ∘ m.trunk

/-- Ordinary regular points of the prescribed level. -/
def locus : Set (Phase ι d) :=
  regFiber (m.integrals l) l.value ∩ ordinary

/-- Conditional Liouville volume. -/
def vol : Measure (Phase ι d) :=
  m.scaling d • (fiberVol (m.integrals l) l.value).restrict ordinary

end Mass

variable {d : ℕ}

def centeredInput (E : ℝ) (J : Biv d) : ℝ :=
  E * ‖J‖ ^ 2 + 2

/-- Center variables zero and trunk regular. -/
def Mass.goodCenter {ι : Type} [Fintype ι] (m : Mass ι) (d : ℕ) : Set (Phase ι d) :=
  {z | z ∈ ordinary ∧ m.com z = 0 ∧ z ∈ regularSet m.trunk}

/-- Centered energy as function of full center and lab data. -/
def Trunk.energy (a : Trunk d) : ℝ :=
  a.2.1 - ‖a.1.2‖ ^ 2 / 2

/-- Centered angular momentum as function of full center and lab data. -/
def Trunk.angular (a : Trunk d) : Biv d :=
  a.2.2 - wedge a.1.1 a.1.2

/-- Base measure differentiating between the centered joints and
recording the center variables. -/
def Level.base (l : Level d) : Measure (Trunk d) :=
  fiberVol l.proj l.value

end OAI.MathematicalPhysics.NewtonianGravity

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spheres

As elsewhere in this library, total functions on coordinate spaces are
used. Here spheres are `shell n`, as subsets of `X n`. Stereographic charts
are indexed by Booleans. Function regularity can be expressed in these
charts, or using ambient regular extensions (e.g. via `ang`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

/-- Unit sphere in n variables (dimension n-1). -/
def shell (n : ℕ) : Set (X n) := {x | len x = 1}

/-- Angular part of a vector; defined as zero at zero. -/
def ang {n : ℕ} (x : X n) : X n := (len x)⁻¹ • x

/-- Ordinary round area measure on `shell n`, as a measure on `X n`. -/
def area (n : ℕ) : Measure (X n) :=
  (n : ENNReal) • Measure.map ang
    (volume.restrict {x : X n | 0 < len x ∧ len x < 1})

variable {d : ℕ}

/-- First coordinate of projection pole: north (+) if b=true, else south (-). -/
def poleSign (b : Bool) : ℝ := if b then 1 else -1

/-- Stereographic coordinates. -/
def stereo (b : Bool) (x : X (d+1)) : X d :=
  (1 - poleSign b * x 0)⁻¹ • X.tail x

/-- Inverse of stereographic projection. -/
def unstereo (b : Bool) (y : X d) : X (d+1) :=
  X.cons (poleSign b * (1 - 2 / (1 + len y ^ 2)))
    ((2 / (1 + len y ^ 2)) • y)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# More sphere definitions

Stereographic chart conventions, shells with an additional real coordinate,
and angular differential operators. Operators on ambient extensions.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ}

/-- Pole of stereographic chart. -/
def stereoPole (b : Bool) : X (d + 1) := X.cons (poleSign b) 0

/-- Chart domain: sphere minus pole. -/
def stereoDom (b : Bool) : Set (X (d + 1)) := shell (d+1) \ {stereoPole b}

/-- Conformal factor for the chart. -/
def stereoFac (y : X d) : ℝ := 2 / (1 + len y ^ 2)

/-- Well-conditioned chart at x (choose further pole). -/
def stereoBest (x : X (d + 1)) : Bool := decide (x 0 ≤ 0)

/-- With time (or radial) coordinate. -/
def shellT (d : ℕ) : Set (X (d + 1)) := {x | X.tail x ∈ shell d}

/-- Product measure on time × sphere. -/
def areaT (d : ℕ) : Measure (X (d + 1)) :=
  Measure.map (Function.uncurry X.cons) (volume.prod (area d))

/-- Orthogonal tangential projection at a unit vector. -/
def tanPart (x v : X d) : X d := v - (x ⬝ᵥ v) • x

/-- Vector field generating a coordinate rotation. -/
def rotVec (i j : Fin d) (x : X d) : X d :=
  x i • axis (X d) j - x j • axis (X d) i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Angular derivative. -/
def rot (i j : Fin d) (f : X d → E) (x : X d) : E :=
  x i • pd j f x - x j • pd i f x

/-- Iterated angular derivatives; outermost first. -/
def rots (w : List (Fin d × Fin d)) (f : X d → E) : X d → E :=
  w.foldr (fun p => rot p.1 p.2) f

/-- Spherical Laplacian, as sum over rotations. -/
def angLap (f : X d → E) (x : X d) : E :=
  (1/2 : ℝ) • ∑ i, ∑ j, rot i j (rot i j f) x

/-- Spatial rotations with a leading extra coordinate. -/
def rotT (i j : Fin d) : (X (d + 1) → E) → X (d + 1) → E := rot i.succ j.succ

def rotsT (w : List (Fin d × Fin d)) (f : X (d + 1) → E) : X (d + 1) → E :=
  w.foldr (fun p => rotT p.1 p.2) f

def angLapT (f : X (d + 1) → E) (x : X (d + 1)) : E :=
  (1/2 : ℝ) • ∑ i, ∑ j, rotT i j (rotT i j f) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

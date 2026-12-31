module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Witness nondegeneracy predicates

We measure a curvature scalar and its first four iterated wave operators.
`HasWitness` is the two-part nonvanishing condition of Swing.4. For a regular
metric it ensures that to first order the responses of the measurements to
metric scalings and diffeomorphisms span all five values. The first column
of our determinant is for log *metric* scale variation (half the column in
the manuscript, which uses log length scale).

For tests involving Killing fields but not scaling, only full rank of their
gradients is needed (`HasWit`). In these tests `useK` selects the starting
scalar: Kretschmann if true, scalar curvature if false.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Five raw scalar invariants. -/
def witScalars (useK : Bool) (g : X 4 → Mat 4) (x : X 4) : X 5 :=
  fun a => (box g)^[a.val] (if useK then kretsch g else scal g) x

/-- Matrix of gradients. -/
def witJac (useK : Bool) (g : X 4 → Mat 4) (x : X 4) : Mat 5 4 :=
  jac (witScalars useK g) x

/-- Witness Jacobian has full rank. -/
def HasWit (useK : Bool) (g : X 4 → Mat 4) (x : X 4) : Prop :=
  ∃ L : Mat 4 5, L.mm (witJac useK g x) = Mat.one 4

/-- A constant metric scaling `t≠0` scales the measurement by `t^(-witPower)`. -/
def witPower (useK : Bool) (a : Fin 5) : ℕ :=
  (if useK then 2 else 1) + a.val

/-- Tangent column for metric scaling. -/
def witWeight (useK : Bool) (g : X 4 → Mat 4) (x : X 4) : X 5 :=
  fun a => -(witPower useK a : ℝ) * witScalars useK g x a

/-- Matrix of variations by metric scaling and coordinate directions. -/
def witMat (g : X 4 → Mat 4) (x : X 4) : Mat 5 :=
  fun a => X.cons (witWeight true g x a) (witJac true g x a)

/-- Nonzero Kretschmann scalar and full witness determinant. -/
def HasWitness (g : X 4 → Mat 4) (x : X 4) : Prop :=
  kretsch g x ≠ 0 ∧ (witMat g x).det ≠ 0

/-- Linearized witness measurements in a metric direction. -/
def linWit (useK : Bool) (g h : X 4 → Mat 4) (x : X 4) : X 5 :=
  pd () (fun t : ℝ => witScalars useK (g + t • h) x) 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

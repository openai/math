module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# The label Jacobian at print

The model for a printing leg is the following. Launch from the
gate center in station geometry; ray covector field on the gate
slice is the spatial derivative of a phase with zero spacetime
covariant Hessian at the center. The transfer map on this graph
has spatial Jacobian `frontD`, computed from the Christoffel
symbols at launch and the derivative of the flow. In particular
one computes `printJac`, how label coordinates are read from
print-event displacements.

This is before the actual pulse construction (useful e.g. for
sender addresses in Send). See `Short` for the gate application,
`Landing` for the comparison with actual ducts.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune

set_option autoImplicit false

variable (g : X 4 → Mat 4) (t : ℝ) (z : Ray.Phase 3) (T : ℝ)

/-- Future-null branch spacetime covector on a slice. -/
def pCov : X 4 := Ray.cov (g (Ray.event t z)) 0 z.2

/-- Slice Hessian of an initial phase with zero cylinder covariant Hessian. -/
def frontSeed : Mat 3 :=
  fun i j => ∑ k, pCov g t z k * christ g (Ray.event t z) k i.succ j.succ

/-- Jacobian from launch spatial point to spatial point at time T,
given Jacobian B for the launch momentum. -/
def frontD (B : Mat 3) : Mat 3 :=
  fun i j =>
    (fderiv ℝ (Ray.flow g 0 t T) z (Pi.single j 1, B.tp j)).1 i

/--
Map endpoint spacetime variations to launch spatial variations
for the wavefront of `frontSeed`. Kills the ray tangent.
-/
def frontBack : Mat 3 4 :=
  let v := (Ray.rhs g 0 T (Ray.flow g 0 t T z)).1
  (frontD g t z T (frontSeed g t z)).inv.mm
    (fun i => X.cons (-v i) (Mat.one 3 i))

/-- Transport label differentials A from launch to print. -/
def printJac (A : Mat 3 4) : Mat 3 4 :=
  Mat.mm (fun i => X.tail (A i)) (frontBack g t z T)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune

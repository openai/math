module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric

/-!
# Coordinates of pulse vertices

We use vertices (`Vertex` = point, frame, scale) both in physical coordinates
and in the shrinking chamber. Both have `E` orthonormal; the scale `L` is in
the same coordinates. `Vertex.phys` converts a chamber vertex to physical.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar
open scoped Matrix

/-- A valid vertex (we don't require nonzero position). -/
structure Seat (g : Met) (v : Vertex) : Prop where
  pos : 0 < v.L
  pull : pull (g v.x) v.E = eta 4
  future : 0 < v.E 0 0
  sliced : Sliced (g v.x)

/-- Axial wave coordinates (quotient by reference null line).
`axis` is the zeroth spatial direction. -/
def axial (z : V 4) : V 3 := tx (z 0 - z 1) (sp (sp z))

namespace Vertex

variable (v : Vertex)

/-- Linear map into vertex coordinates. -/
def into (z : V 4) : V 4 :=
  v.L⁻¹ • (v.E⁻¹ *ᵥ z)

/-- Sends spatial displacement to axial wave coordinates. -/
def axialMat : Mat 3 3 :=
  Matrix.of fun i j => axial (v.into (tx 0 (Pi.single j 1))) i

/-- Convert a chamber vertex into a physical one. -/
def phys : Vertex :=
  ⟨Cyl.ofI v.x, Cyl.frame .i v.x * v.E, Real.exp (-(v.x 0)) * v.L⟩

/-- Read frequency and direction in this frame, given metric at the point
and nonzero spatial momentum. -/
def freq (G : Mat 4 4) (p : V 3) : ℝ :=
  (v.Eᵀ *ᵥ wav G p) 0

def view (G : Mat 4 4) (p : V 3) : V 3 :=
  -(v.freq G p)⁻¹ • sp (v.Eᵀ *ᵥ wav G p)

end Vertex

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Interface at the start of the pulse

Before constructing a pulse experiment we need an old solution, and we
load some of its information here. The advanced time label of the cut is
immaterial in this specification: in particular we can talk of realizing
a cargo at *any* starting time. Note also that although a full perturbed
solution includes radiation data for all time, this specification only
requires the incoming characteristic datum, corner charges, the height
of the edge and an overall length scale.

The datum has been extended beyond the edge; we shall require agreement
with the given geometry through some unspecified margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

structure Cargo where
  ε : ℝ
  inlet : Inlet
  /-- Starting depth (w-coordinate) of CH. -/
  edge : V 3 → ℝ

structure Cargo.Good (c : Cargo) (k : ℕ) : Prop where
  pos : 0 < c.ε
  inlet : c.inlet.Good k
  bound {n} : rad n = 1 → c.edge n ∈ Ioo 0 2
  edge {n} : rad n = 1 → ContDiffAt ℝ k c.edge n

/-- Quiet charges, as used before perturbing. -/
structure Cargo.Composed (c : Cargo) : Prop where
  bill (q) : c.inlet.bill q = (c.ε, 0, 0)
  left (q) : c.inlet.left (0,q) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

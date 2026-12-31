module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Frame

/-!
# Gauge lift at the ribbon seed

Leading indicial polarizations at a single value of the metric
and pose/slot data on axis (a `Dot`). Take components in the
limiting null frame. The TT response `B` is conformal and invertible
on the solid locus, and `G` reads off gauge components from TT.
`Dot.lift` is used already for the design of the uncut solution:
it puts the right gauge component on the incoming ribbon mode for
the later matching with the indicial solution. Its smoothness is
in `LiftAPI`; see also `Polarizations`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch

set_option autoImplicit false

public section
noncomputable section

open Ribbon ER

variable [Epoch]

@[expose] section

abbrev Dot := Ten ℝ × Source.Slots cfg

/-- Algebraically valid axis data. -/
def Dot.Solid (d : Dot) : Prop := Temporal (unpack d.1) ∧ d.2.Valid

namespace Dot
variable (d : Dot)

/-- Spatial-angular columns in the aligned chart, in spacetime. -/
def screenSeed (i : Fin 2) : X 4 :=
  X.cons 0 ((jac d.2.pose.fwd Cyl.focus).tp i.succ)

/-- Velocity (time component one). -/
def raySeed : X 4 :=
  let g := unpack d.1
  let p := d.2.pose.ray.2
  Ray.clock g 0 p • Ray.vel g 0 p

/-- Null frame at the axis (the central limit of the ribbon frame). -/
def frame : Mat 4 :=
  ScaleGeom.axFrame (unpack d.1) d.raySeed (d.screenSeed 0) (d.screenSeed 1)

/-- The leading matrix polarizations in our frame. -/
def lead (j : Fin 2) : Ten ℝ :=
  inFrame d.frame (Source.column d.1 d.2 (Source.root cfg) j)

/-- Response on TT. -/
def B : Mat 2 :=
  ![fun j => (tt (d.lead j)).re, fun j => (tt (d.lead j)).im]

/-- Gauge value from TT, as a four-by-two matrix. -/
def G : Mat 4 2 :=
  Mat.mm (fun i j => gauge (d.lead j) i) d.B.inv

end Dot
end

/-- In the frame approximating the deep tube frame, the indicial
gauge component per unit circular TT mode. -/
def Dot.lift (d : Dot) : Four ℂ := fun i => ⟨d.G i 0, -d.G i 1⟩

theorem Dot.lift_eq (d : Dot) :
    d.lift = fun i => ⟨d.G i 0, -d.G i 1⟩ := by
  unfold lift
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch

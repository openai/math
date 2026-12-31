module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalProvisions
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectTemplate

/-!
# Handoff from pulse construction to physical arguments

Through the late deck seam. The ray address here is the angle at pulse entry
(before continuing through the old hearth to locate a label of the core).
The ferry family needs regularity along each segment only.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
open Set

open SmoothBranching

structure Route (a : Hearth) (d : ℝ × V 3 → Backdrop) (l : ℝ) (disk : Set (V 3))
    (f : ℝ × V 3 → News) (R : Optics.Patterns 3) (B : ℝ × V 3 → Pulse.Ferry) : Prop where
  available (z) : z ∈ Ioo l 1 ×ˢ disk → (B z).Available
  matchAP (z) : z ∈ Ioo l 1 ×ˢ disk → (B z).Match a
  reads (z) : z ∈ Ioo l 1 ×ˢ disk → a.Reads (B z).hP.mat (f z)
  finale (z) : z ∈ Ioo l 1 ×ˢ disk → Finale (B z).R (d z).cyl.g (B z).hF
  edge (z) : z ∈ Ioo l 1 ×ˢ disk → (B z).f = fun n => R.f (z,n)
  addr (z) : z ∈ Ioo l 1 ×ˢ disk → ∀ n, rad n = 1 → (B z).addr n = R.A (z,n)
  series (y) : y ∈ disk → Pulse.Ferry.Series (Ioo l 1) (fun x => B (x,y))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

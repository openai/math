module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs

/-!
# The optical phases used in the spacetime arguments

Edge at depth `f` in the late cylinder. As `b` increases, we have successively:

* one winning ray at each cut point,
* gap between slopes at some cut point,
* edge fully subsumed by the auxiliary horizon (height `h`) or its interior.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
open Set
open SmoothBranching

structure Phase (d : Backdrop) (f : V 3 → ℝ) (b B C : ℝ) : Prop where
  lt : B < C
  edge : d.cyl.Edge 6 f
  single : b ≤ B → d.cyl.Single (d.cyl.cap f)
  gap : b ∈ Ioo B C → d.cyl.Gap (d.cyl.cap f)
  short : b < C → ∃ n, rad n = 1 ∧ f n < d.h (0,n)
  long : C ≤ b → ∀ n, rad n = 1 → d.h (0,n) ≤ f n
  contact : b = C → ∃ m, rad m = 1 ∧ ∀ n, rad n = 1 → (d.h (0,n) = f n ↔ n = m)
  deep : C < b → ∀ n, rad n = 1 → d.h (0,n) < f n

/-- Whole edge strictly escapes the auxiliary horizon. -/
def Easy (d : Backdrop) (f : V 3 → ℝ) : Prop :=
  ∀ n, rad n = 1 → f n < d.h (0,n)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

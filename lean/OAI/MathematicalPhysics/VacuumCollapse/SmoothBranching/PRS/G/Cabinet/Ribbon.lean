module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step

/-!
# Compatible coordinates at the seam

For gluing the two wing charts. Here
we just need the germs at the seam (the lowering of the bent seam has
already taken place, as in `Cabinet.Steps`). The main requirement is
`Sync.flip`: the coordinate match across the seam must respect the
physical metrics as germs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology

variable {X : Type}

open CapWing

/-- In a seam collar, use Cartesian coordinates made compatible.
At large radius ask just for usual isotropic coordinates. -/
structure Ribbon [TopologicalSpace X] (a : Car X) (F : Bool → X → V 4 → V 4) :
    Prop extends Gauge.Sync a F where
  smooth (b x y) : Through (F b) x (base a.R y)
  base (b x y) : F b x (base a.R y) = tx 0 y
  speed (b x y) : 0 < pd 0 (fun p => F b x p 0) (CapWing.base a.R y)
  tail (y) : 1.5 * a.R ≤ rad y →
    ∀ᶠ p in 𝓝 (CapWing.base a.R y), ∀ b x, F b x p = isoChart a.R p

class RibbonAPI : Prop where
  build {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X} :
    Prepared a r → ∃ F, Ribbon a F

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet

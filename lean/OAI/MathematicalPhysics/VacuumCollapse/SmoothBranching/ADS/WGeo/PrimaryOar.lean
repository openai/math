module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroNeedle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncTrio

/-!
# Primary: infinitesimal steering

Reflecting proof; ADS astroid steering. The field command has two
components (time and impact). After solving the primary-cell linearized
system in axial symmetry, we are to hit both

* a specified change in the energy rate (up to a constant)
* zero change in the meridian velocity.

We do this in the primary model problem itself. Comparison estimates
can then transfer the precision to the full problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem
open WGeo.Prime (stem)

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through] [Stencil] [Turn]

namespace Oar

def oar (offset : K) : Trio :=
  Trio.mk 0 (fun n => 2 * Turn.cmd n + offset) (KS2.grad Turn.imp)

def response (j : Trio) (y : Bud) (n : KS2) : Fin 3 → K :=
  difZ afWind stem.X y.X n - j.second n • n.val - j.third n

end Oar

open Oar

/-- Command achieves the specified infinitesimal response. -/
class OarTheory : Prop where
  hit :
    ∃ (y : Bud) (offset k : K),
      let j := oar offset
      Prime.Allowed (1-a₀) { (0 : Aux) with y := y } ∧
      Price (-(c 34 : ℝ)) (y, offset, k, j) ∧
      (∫ᶻ n, j.second n * stem.ρ n ∂kProb2) = 0 ∧
      stem.dG y = -j.bend stem.X ∧
      difZ miss stem.toBud y = 0 ∧
      ∀ n,
        response j y n ⬝ᵥ n.val = Stencil.poly (n.val 2) + k ∧
        response j y n 2 - (response j y n ⬝ᵥ n.val) * n.val 2 = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Lower bound from boundary energy

Coercivity of the energy on a small slice of an actual
development, up to derivative loss and a cubic error. We use
this at the end of the bootstrap in the sharp lower bound on
the lifespan.

Here we take a stereo representative and its relationship to the
connection and curvature variables as given. No gauge or information
about the past evolution is needed for this result. We work in
ultrafilter language to match the bootstrap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open Ultra

open Soft.Geo

/-- Compact metric and interior Weyl identities. -/
structure ReflectsAt (g : Reel) (w : Rep) (y : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ w y
  metric : w y = pull ESU.eta ((g (Skin.disk.showP y)).cof * Skin.disk.jac y)
  weyl : 0 < defZ y →
    let p := g (Skin.disk.showP y)
    let j := Skin.disk.jac y
    Coord.weyl w y = defZ y • lowerR (p.cof * j) (pull₂ j p.r)

class WeighAPI : Prop where
  coercive {a b x ε E : Hy ℝ} {g : Hy Reel} {w : Hy Rep}
      (live : Ev (Live a b g)) (fits : Ev ((x : ℝ) ∈ Ioo a b))
      (refl : Ev (∀ y ∈ tube, y 0 ∈ Ioo a b → ReflectsAt g w y))
      (energy : Ev ((E : ℝ) = |(charges (Rep.stress w) x).1|))
      (eps_pos : Ev (0 < (ε : ℝ))) (eps_tiny : ε ≺ 1)
      (price : ∀ w : List (Fin 4), w.length ≤ 1 → ∀ p : Hy ESU, Ev (p ∈ iSlab (box x)) →
        ‖Ederivs w (weyl g) p‖ ≲ ε ∧ ‖Ederivs w (conn g) p‖ ≲ ε) :
    slice x (weyl g) ^ 4 ≲ ε ^ 2 * (E + ε ^ 3) ∧
    (Ev ((charges (Rep.stress w) x).1 < 0) → E ≲ ε ^ 3)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

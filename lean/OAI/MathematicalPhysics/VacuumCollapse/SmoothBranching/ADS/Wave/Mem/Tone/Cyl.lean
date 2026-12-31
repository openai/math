module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Spherical Laplacian on cylindrical bands

Reflecting proof. In rescaled vertical (`y`) and longitude (`φ`)
coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

class Cyl : Prop where
  lap : ∀ [Zoom] {p : KS2 → K}, SmoothZ p Set.univ →
    ∀ {ell y : K} (φ : K), ell ≠ 0 → |ell * y| < 1 →
      let f := fun y φ => p (KS2.longitude φ (ell*y))
      let w := fun y => 1 - (ell*y)^2
      let g := fun y => w y * difZ (fun t => f t φ) y 1
      w y * ell^2 * KS2.lap p (KS2.longitude φ (ell*y)) =
        w y * difZ g y 1 + ell^2 * difZ (fun x => difZ (f y) x 1) φ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone

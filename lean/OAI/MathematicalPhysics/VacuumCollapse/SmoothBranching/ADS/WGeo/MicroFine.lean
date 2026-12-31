module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroCompass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Stencil

/-!
# Reading of the angular field

Reflecting proof; ADS, `isynth`, `hgeo`. This is a contract for the regular
station. The optical velocity at the primary:

* is independent of phase to a very high precision;
* taken in phase average, is exactly axial, and analytic to ample width;
* is a perturbation of the design velocity, with specified
  fine-scale energy and meridional behavior (`MicroFine.micro`).

As in the design calculation, motion in longitude does not need as precise
a specification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open scoped Matrix

variable [Request] [Design] [Book] [Block] [Loom] [Loft] [Vapor] [Prime] [Stencil] [Cleared]

local notation "v" => Cleared.x.boat
local notation "ideal" => afWind Prime.stem.X

class MicroFine : Prop where
  avg (θ) : Price (0.17 * (s 600 : ℝ)) (windRead v θ - breeze v)
  odd (n) : breeze v (-n) = -breeze v n
  spin (a n) : breeze v (KS2.rotate (KS3.az a) n) =
    KS3.rotate (KS3.az a) *ᵥ breeze v n
  width : RegularZ (c 85) (breeze v) Set.univ
  rough : Price (Bb - 2 * Vv) (breeze v - ideal)
  micro : ∃ k : K, Price (-(c 85 : ℝ)) k ∧ ∀ n,
    let d := breeze v n - ideal n
    Price (Bb + 0.03 * Vv) (d ⬝ᵥ n.val - Stencil.amp * (Stencil.poly (n.val 2) + k)) ∧
    Price (Bb + 0.03 * Vv) (d 2 - (d ⬝ᵥ n.val) * n.val 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

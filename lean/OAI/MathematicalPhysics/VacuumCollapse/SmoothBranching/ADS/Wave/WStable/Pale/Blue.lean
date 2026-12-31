module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PaleAPI

/-!
# Haze scales

Companion geometry to `Pale.Speed`. These estimates allow subpower losses
in **log** d⁻¹, so that both the primary width ratio parameter and its
inverse fit comfortably while the minority energy fraction is strictly
small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

class Blue : Prop where
  log_pos : 0 < logPlume
  log_big : 1 ≺ₖ[haze] logPlume
  log_price : ExactPrice 0 logPlume
  time (i) : Shadows (pose.T i) (book.T i)
  mass_pos (i) : 0 < mass i
  mass_price (i) : ExactPrice 0 (mass i)
  mass_major (i) : mass (major i) ≐ₖ[haze] 1
  mass_minor (i) : mass (minor i) ≐ₖ[haze] logPlume⁻¹
  beta_size (i) : beta i ≐ₖ[haze] 1
  f_pos (i) : 0 < f i
  f_size (i) : f i ≐ₖ[haze] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

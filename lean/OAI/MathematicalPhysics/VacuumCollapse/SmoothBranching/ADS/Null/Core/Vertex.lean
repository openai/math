module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas

/-!
# Chart at a vertex

We use that the spatial coordinates at the pole are orthogonal
of scale 1/16.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

open RM
open scoped Matrix

class VertexAPI : Prop where
  freq_north (s : SPatch) {x : V 3} (h : S3.z (s.pt x) = 1) (ξ : V 3) :
    rad (s.freq x *ᵥ ξ) = rad ξ / 16

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

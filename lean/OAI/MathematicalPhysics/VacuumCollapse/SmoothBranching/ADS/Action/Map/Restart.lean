module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI

/-!
# Local restart in the retarded gauge

The history has already started actual evolution and we want to
continue through a slightly longer interval, in the same gauge.
Compare ADS xlocal. We don't specify the size of the increment; for
longer evolution, one needs a separate persistence argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

public section

open Set CEFE RM
open scoped Topology

class Restart [Primitive] : Prop where
  local_extension [StagePt] (ha : Ambient) {a t : ℝ} {f : ESU → Phase}
    (hw : ∀ᶠ s in 𝓝 t, ∀ p : ESU, p.1 = s → ESU.z p = 0 → BackgroundWall pump p)
    (ht : 0 ≤ t) (hat : a < t) (hb : Book a t f) (hg : Gauged t f)
    (hth : ∀ p ∈ iSlab (Iic t), Thread (f p).solder 0) :
    ∃ s, t < s ∧ ∃ f', Book a s f' ∧ Gauged s f' ∧ EqOn f' f (iSlab (Iic t))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

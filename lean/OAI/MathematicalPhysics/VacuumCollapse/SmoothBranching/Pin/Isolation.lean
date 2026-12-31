module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach

/-!
# Isolation of the pin

For crease geometry, tangency in the whole shell gives `Pinned`
(also through spacelike shell extensions). This connection enables escape
functions as in Xg.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false
noncomputable section

open Bichar Set

class IsolationAPI : Prop where
  widen_shell {g : Met} {a b c d P : ℝ} {e : Phase}
      (ht : Tangency g P {x | rad x ∈ Icc a b} e)
      (hs : Geometry.Setup g c d)
      (hP : 0 < P) (hper : shift P g = g)
      (hc : 0 < c) (hca : c ≤ a) (hbd : b ≤ d)
      (hrad : ∀ r ∈ Icc c a ∪ Icc b d, Geometry.Radial g r) :
      Tangency g P {x | rad x ∈ Icc c d} e

  pinned {g : Met} {a b P : ℝ} {e : Phase}
      (ht : Tangency g P {x | rad x ∈ Icc a b} e)
      (hs : Geometry.Setup g a b)
      (hP : 0 < P) (hper : shift P g = g) :
      Geometry.Pinned g a b P (fun t => tx t (pRay g 0 e t).1)

namespace Tangency
export IsolationAPI (widen_shell pinned)
end Tangency

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

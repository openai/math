module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI

/-!
# Time delay at finite regularity

As `DelayAPI`; we need only high finite regularity to use the same
terminal barrier proof. This version is also used in proving
the result on finite regularity wall records.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

public section

open Set Filter Topology

class DelayFiniteAPI : Prop where
  open_shortcut₃₀ {M : Mfd 4} {W : Wall M} {U : Set M}
      (h : W.Local 30 U) {x y}
      (hx : x ∈ W.face U) (hy : y ∈ W.face U)
      (hc : W.h.Causal U x y) (hn : ¬ cylLE (W.mark x) (W.mark y))
      (hcl : ∀ᶠ z in 𝓝[W.face U] y,
        z ∈ closure (W.face U ∩ W.h.future U {x}) → W.h.Causal U x z) :
    ∀ᶠ z in 𝓝[W.face U] y, W.h.Causal U x z

namespace Local
export DelayFiniteAPI (open_shortcut₃₀)
end Local

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

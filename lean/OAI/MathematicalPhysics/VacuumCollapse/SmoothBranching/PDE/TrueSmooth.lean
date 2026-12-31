module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.GlueTrueSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Local propagation of smoothability (API)

In vacuum, there is no "first failure" of smoothability: a point is smoothable
if all strictly causally prior points are. See `PDE.Harmonic`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

class RegularityPropagation : Prop where
  trueSmooth_of_past {M : Mfd 4} {g : Lor M} {U : Set M} {x : M}
      (hg : g.RicciFlat 40 U) (hx : x ∈ U)
      (hp : ∀ y, g.Causal U y x → y ≠ x → g.TrueSmooth y) :
    g.TrueSmooth x

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

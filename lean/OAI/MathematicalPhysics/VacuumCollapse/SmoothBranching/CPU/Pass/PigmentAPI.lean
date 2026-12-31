module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Pigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Rain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned

/-!
# Passage pigment across a scheduled crossing

The clean comparison assertions (`Visible`) at the marked rays for an
integral focused bridge. The wave side uses the extended (clipped)
coefficient but the reader sensor integrates physical variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

open Ultra Cal Stab Geo

class PigmentAPI [Device] [Program] [Built] [Bench] [Scope] [Stock]
    [Rain] [Pigment] [Ink] : Prop where
  visible [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ i : Hy ℤ, Visible t p i (Rain.bow t p i)
      (Ch.clip (linT (factory t.req))) (uT (factory t.req))

namespace InkSlot
export PigmentAPI (visible)
end InkSlot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

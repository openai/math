module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI

/-!
# Strip signals

The signal output needed on the actual chambers of passage A, including
for the reflecting problem, in `Chatter`; `Chatters` for the chamber stage.

Here we work past that step: strict signals on actual closed
chambers through to a uniformly wide strip at actual horizon seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

section
namespace World
open Set Filter Graph Signal
open scoped Topology

/-- Signal package of actual chambers (passage A). -/
structure Chatter (gi ge : V 4 → Mat 4 4) (T : ℝ) (red : V 3) (h : RadGraph) : Prop where
  pos : 0 < T
  release : Release gi (Ici 0) T
  flash : Flash ge univ T 0.137 0.183
  itube : TubeI gi (Ici 0)
  etube : TubeE ge univ
  pings :
    ∃ ε > 0, ∃ U ∈ 𝓝 red, ∀ᶠ k : ℕ in atTop, ∀ x ∈ U ∩ disk, ∀ p ∈ eCoords,
      p 0 = -(k * T) → -h.gap p ∈ Icc 0 ε →
      Relay gi ge iCoords eCoords (tx ((k + 1 : ℝ) * T) x) p

end World
end

namespace Closed
open Filter Chambers

class Chatters [Chambers] [EmitterStart] [Passage] : Prop where
  chatter : ∀ᶠ n in atTop, World.Chatter (gi n) (ge n) period EmitterStart.x (Passage.h n).toRadGraph

end Closed

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

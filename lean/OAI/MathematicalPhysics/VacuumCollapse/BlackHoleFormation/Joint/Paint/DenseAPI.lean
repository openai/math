module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs

/-!
# Joint construction: density and compactness for eternal influence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Middle Set Filter
open scoped Topology

/-- **Density.** Every interior-shell endpoint of arbitrarily long causal
histories is approximated by endpoints of strict signals starting on the
periodic pin itself.
-/
class DenseAPI : Prop where
  dense {g : Middle.Met} {P : ℝ} {e : Bichar.Phase}
      (setup : Geometry.Setup g rim stop)
      (per : Function.Periodic g (tx P 0)) (pos : 0 < P)
      (tan : Pin.Tangency g P annulus e)
      {x : V 3} (hx : x ∈ floorSet g) (hi : x ∈ interior annulus)
      {U : Set (V 3)} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧
      (Lor.ofSlice g).Chron eCoords (tx (-n*P) e.1) (tx 0 y)

/-- Compactness services on a reference deck, independently of its eventual use. -/
class CompactAPI : Prop where
  floor_cp {g : Met} : Geometry.Setup g rim stop → IsCompact (floorSet g)
  reach_cp {g : Met} {B : Middle.Base} {μ : ℝ} :
    IsCompact (floorSet g) → B.Ok 1 10 → B.StaticTail μ → IsCompact (reach g B B.gm)
  causal_closed {B : Middle.Base} {μ : ℝ} :
    B.Ok 1 10 → B.StaticTail μ →
    IsClosed {z : V 4 × V 4 | (Lor.ofSlice B.gm).Causal B.hold z.1 z.2}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

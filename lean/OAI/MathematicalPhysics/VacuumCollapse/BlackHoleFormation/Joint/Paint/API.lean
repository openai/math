module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Core
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreasePaint

/-!
# Joint construction: passage to actual gate influence

The gate trace of the reference eternal influence is valid. In runs, the
corresponding *actual* gate trace converges to it (not just an upper bound).
This trace really describes the paint of the actual exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Middle Set Filter
open scoped Topology

open SmoothBranching.Glue

open SmoothBranching.Middle.Deck

class Reference [BaseStation] [Deck] : Prop where
  valid : Cut.Gate.Valid ref.G ref.last refGate
  compact : IsCompact (reach BaseStation.e ref ref.gm)

class Sequence [BaseStation] [Chambers] [Deck] [Mids] : Prop where
  valid : ∀ᶠ n in atTop, Cut.Gate.Valid ref.G ref.last (runGate n)
  high : ∀ᶠ n in atTop, ∀ x ∈ floorSet (Chambers.ge n), 0.135 < rad x
  converges : Cut.Gate.Converges ref.G ref.last atTop runGate refGate
  upper : ∀ U : Set (V 4), IsOpen U → reach BaseStation.e ref ref.gm ⊆ U →
    ∀ᶠ n in atTop, reach (Chambers.ge n) ref (Mids.gm n) ⊆ U

attribute [local instance] fixedLabels fixedTrims makeWorlds

class Match [Chambers] [Deck] [Mids] [Fars] [Layouts] : Prop where
  mid : ∀ᶠ n in atTop, ∀ p ∈ ref.hold,
    (Layouts.L n).roof.mid p ∈ (Worlds.w n).paint ↔ p ∈ reach (Chambers.ge n) ref (Mids.gm n)
  far : ∀ᶠ n in atTop, ∀ p ∈ Far.core ref.G ref.last,
    (Layouts.L n).roof.far p ∈ (Worlds.w n).paint ↔
      ∃ z ∈ runGate n, (Far.farLor (Fars.h n)).Causal (Far.core ref.G ref.last) (tx ref.G z) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDev

/-!
# Joining interface (V Q0)

We use the following output of gluing (`Joined.Sound`):

* A gluing of the middle and far pieces with the wider band — this
  will recover the full regularity with which we need to reach the edge;
* A gluing of all three pieces through the horizon (principal
  construction, physical);
* At edge points, local isometric maps into the interior either
  of the wider gluing or of the auxiliary early geometry.

In particular we need no larger joint gluing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Q
open Cyl (rad)

/-- Two pieces overlapping exactly on the gate. -/
structure AtGate (P : Pieces) (B : Set (X 3))
    (W : ST) (mid far : X 4 → W) : Prop where
  left : (P.mid.world B).ClosedPiece W 40 mid
  right : (P.far.world B).ClosedPiece W 40 far
  overlap : ∀ y ∈ Middle.region B, ∀ z ∈ P.far.region B,
    mid y = far z ↔ ∃ x ∈ B, X.cons 1 x = y ∧ X.cons (-P.far.gate) x = z

/-- A middle/far gluing with the wider band. -/
structure MF (P : Pieces) where
  world : ST
  mid : X 4 → world
  far : X 4 → world

namespace MF

variable {P : Pieces} (G : MF P)

def midPart : Set G.world := G.mid '' Middle.region P.band
def farPart : Set G.world := G.far '' P.far.region P.band
def foot : Set G.world := (G.mid ∘ X.cons 0) '' P.band

/-- Wider gluing; only boundary is a spacelike base. -/
structure Sound : Prop where
  reg : G.world.Regular 40
  sc : G.world.SC
  gate : AtGate P P.band G.world G.mid G.far
  cover : G.midPart ∪ G.farPart = G.world.pts
  base : G.world.Base G.foot

end MF

/-- Both gluings. -/
structure Joined (P : Pieces) where
  mf : MF P
  world : ST
  early : X 4 → world
  mid : X 4 → world
  far : X 4 → world
  edge : Set world
  mark : X 3 → world

namespace Joined

variable {P : Pieces} (G : Joined P)

def earlyPart : Set G.world := G.early '' P.early.trimSet
def midPart : Set G.world := G.mid '' Middle.region preBand
def farPart : Set G.world := G.far '' P.far.region preBand
def foot : Set G.world := G.mark '' Set.univ

abbrev dev : Dev (Atlas.euclid (d := 3) Set.univ) := ⟨G.world, G.mark⟩

/-- Principal gluing and the crucial interface for recovering level J
at the edge (`across`). -/
structure Sound (v : CData (X 3)) : Prop where
  mf : G.mf.Sound
  reg : G.world.Regular 40
  sc : G.world.SC
  early : P.early.trim.ClosedPiece G.world 40 G.early
  fold : ∀ y ∈ P.early.trimSet, ∀ x ∈ Middle.region preBand,
    G.early y = G.mid x ↔ ∃ z ∈ P.early.seam, Fold.early z = y ∧ P.mid.start z = x
  gate : AtGate P preBand G.world G.mid G.far
  disjoint : Disjoint G.earlyPart G.farPart
  cover : G.earlyPart ∪ (G.midPart ∪ G.farPart) = G.world.pts
  realizes : G.dev.Realizes v
  panel : G.world.Panel G.foot G.edge
  early_foot : ∀ y ∈ P.early.trimSet, G.early y ∈ G.foot ↔ y 0 = 0
  far_foot : Disjoint G.farPart G.foot
  early_edge : ∀ y ∈ P.early.trimSet, G.early y ∈ G.edge ↔ P.early.gap y = 0
  mid_edge : ∀ y ∈ Middle.region preBand, G.mid y ∈ G.edge ↔ rad y = 1
  far_edge : ∀ y ∈ P.far.region preBand, G.far y ∈ G.edge ↔ rad y = 1
  across : ∀ p ∈ G.edge,
    (∃ f, G.world.PieceAt P.early.aux 40 f p ∧ P.early.aux.Interior (f p)) ∨
    ∃ f, G.world.PieceAt G.mf.world 40 f p ∧ G.mf.world.Interior (f p)

end Joined

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

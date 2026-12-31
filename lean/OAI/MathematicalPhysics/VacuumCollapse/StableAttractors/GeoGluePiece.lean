module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt

/-!
# Isometric pieces

Predicates for gluing spacetimes. Intended for `1 ≤ k` and both spacetimes regular at `k`.
Thus the metric regularity index is `k` and we use the full atlas regularity `k+1`.

A piece is a time-orientation-preserving isometric embedding, with the relative topology
and compatible at this regularity; a germ requires this only locally (then local
embeddedness follows from the inverse function theorem). At boundary points a piece
need not be open; we have predicates to assert that it is.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

/-- A closed subset relative to another set. -/
def RelClosed {P : Type} [TopologicalSpace P] (s t : Set P) : Prop :=
  t ⊆ s ∧ closure t ∩ s ⊆ t

namespace ST

variable (S T : ST)

/-- An isometric piece. -/
structure Piece (k : ℕ∞) (f : S → T) : Prop extends S.IsoEmb T f where
  reg : S.Map T.toAtlas (k+1) f

/-- A piece with relatively open image. -/
structure OpenPiece (k : ℕ∞) (f : S → T) : Prop extends S.Piece T k f where
  relOpen : RelOpen T.pts (f '' S.pts)

/-- A piece with relatively closed image. -/
structure ClosedPiece (k : ℕ∞) (f : S → T) : Prop extends S.Piece T k f where
  relClosed : RelClosed T.pts (f '' S.pts)

/-- An isometric piece at a point (assumed in source domain). -/
structure PieceAt (k : ℕ∞) (f : S → T) (p : S) : Prop extends S.IsoAt T f p where
  reg : S.MapAt T.toAtlas (k+1) f p

/-- An open isometric piece at a point. -/
structure OpenPieceAt (k : ℕ∞) (f : S → T) (p : S) : Prop extends S.PieceAt T k f p where
  onto : 𝓝[T.pts] (f p) ≤ Filter.map f (𝓝[S.pts] p)

/-- The relative topology on points is second-countable. -/
abbrev SC : Prop := SecondCountableTopology S.pts

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

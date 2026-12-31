module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SectionModel
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Generic

/-!
# Small system generators

A unary triangle with one end on an external packet wire (using
compressed slots there), optionally restricted to an external marker.
Use the centered generic indicator as a generator for the small system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Square.Viewer

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {ι : Type} {S : Space} {A : Slots G ι S} {B : Surface G}
variable {F : Fam B.D} [Scene F] (V : Viewer A F)

/-- External predicate constraint. -/
def bar (u : S.pred Mat.one) : F := F.free.val ⊓ V.ext.inc (OrderDual.toDual u)

def tile (i : Bool) (p : Pack) (k : ι) (s t : Strip G) : F :=
  V.slot i (.single k s.profile) ⊔ V.bar (A.core p (.single k t.profile))

def triangle (i : Bool) (p : Pack) (f : Age G) : F :=
  F.free.val ⊓ ⨅ (n : ℕ) (k : ι) (s : Strip G) (t : Strip G) (_ : Test (f.trunc n).toProfile s t),
    V.tile i p k s t

inductive Lantern (i : Bool) : F → Prop where
  | ext (u) : Lantern i (V.bar u)
  | test (p : Pack) (f : Age G) (u : S.pred Mat.one)
      (pos : 0 ≤ f) (null : B.score.Null f) (width : Age.H f < p.size)
      (apart : Apart p u) :
      Lantern i (V.triangle i p f ⊔ V.bar u)

def spark (x : F) : Score2 F.Generic :=
  (Score2.ind (F.gen x)).addConst (-rk (F.gen x))

def wick (i : Bool) : Set (Score2 F.Generic) :=
  {z | ∃ x, V.Lantern i x ∧ z = spark x}

end Square.Viewer
end OAI.NumberTheory.Langlands.BlochKato

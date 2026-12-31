module

public import OAI.NumberTheory.Langlands.SectionContext

/-!
# Joint volumes with background (centering theorem) — spaces and deployments

* ROOM: tensor-tree of spectator bundles; when evaluating volumes we require each
  factor neutral.
* SLOT: tape and width. A guest is such a slot seated somewhere in a room.
* TRACE: fixed finite-degree cut (`Rational` is equivalent to finite degree).
* BOND: a diagonal deployed at any pair of disjoint seats.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

abbrev Room (R : Arith) := Ctx R.Bundle

structure Trace (T : Room R) where
  val : T.space.Cut
  rat : T.space.Rational val

/-- Cylinder deployment. -/
def cyl {T U : Room R} (a : T.Emb U) : T.space.Cut → U.space.Cut :=
  a.insertA fun A => A

/-- One tape. All tapes (active and incident spectators) use the same sample. -/
structure Source (s : Sample p G) where
  k : KernelSource R G
  good : k.Good s 1

abbrev Source.t (M : Source s) : VTape R G := ⟨M.k, s⟩

structure Slot (s : Sample p G) where
  M : Source s
  /-- Signed width. -/
  w : ℝ

abbrev Slot.mu (x : Slot s) := x.M.k.mult

def Slot.paid (x : Slot s) := max x.w 0

abbrev Slot.room (x : Slot s) : Room R := x.M.t.leaf x.paid

abbrev Slot.space (x : Slot s) : R.Bundle := x.room.space

structure Guest (s : Sample p G) (T : Room R) where
  x : Slot s
  port : x.room.Emb T

variable {T U : Room R}

def Guest.map (g : Guest s T) (a : T.Emb U) : Guest s U := ⟨g.x, g.port.trans a⟩

/-- Last seat. -/
abbrev rear (T : Room R) (x : Slot s) : Guest s (T.pair x.room) := ⟨x, .inr ..⟩

def Slot.kernel (x : Slot s) (P : LProfile G) : x.space.Cut :=
  x.M.t.kernel x.paid P

/-- Oriented y → x. Room order: x, y. Extends `VTape.diagonal` to different tapes. -/
def diag (y x : Slot s) (P : LProfile G) : (x.room.pair y.room).space.Cut :=
  y.M.k.sections s y.paid x.space (x.kernel P)

open Classical in
/-- Deployed diagonal. Off-spec (overlapping deployments), no constraint. -/
def bond (g h : Guest s T) (P : LProfile G) : T.space.Cut :=
  if d : h.port.Disjoint g.port then
    cyl (h.port.join g.port d) (diag g.x h.x P)
  else ⊤

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen

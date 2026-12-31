module

public import OAI.Geometry.PlaneColoring.Book.Atlas
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
# Atlas of squares, rays, and incidences

Each square is indexed up to a choice of frame. A bar specifies how a side of
the square meets a ray. `Base.gaps` gives the possible angular gaps between
pipes of the same type.
-/

set_option simd.tableDir "Book/Atlas"

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open SIMD

namespace Base

noncomputable def squares : Table Square := packed_table% "square"

noncomputable def rays : Table Ray := packed_table% "ray"

noncomputable def bars : Table Bar := packed_table% "bar"

noncomputable def chunk : Table (BitVec 16) := packed_table% "chunk"

noncomputable def cell : Table (BitVec 12) := packed_table% "cell"

/-- Allowed gaps, assuming same type. -/
def gaps (p q : Q) : BitVec 12 :=
  let c := chunk.row (p ++ q.extractLsb' 4 6).toNat
  cell.row (c ++ q.extractLsb' 0 4).toNat

end Base

def base : Atlas where
  ns := table_count% Base.squares
  square i := Base.squares.row i.toNat
  nr := table_count% Base.rays
  ray i := Base.rays.row i.toNat
  nb := table_count% Base.bars
  bar i := Base.bars.row i.toNat
  pairOk x := x.p.ty == x.q.ty && (Base.gaps x.p x.q).getLsbD x.d.toNat

end OAI.Geometry.PlaneColoring.Book

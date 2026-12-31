module
public import OAI.Geometry.PlaneColoring.Book.Core
meta import OAI.Tactic.SIMD.PackedTable

/-!
Which SAT query to use for each ticket discarded by polish.

Each entry identifies a corner and frame transformation that realizes a query. The coverage
proof checks that these queries exclude every listed record.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Polish
open Book SIMD

structure Hint where
  corner : Ix
  first : Bool
  same : Bool
  turn : GI
  triple : Bool
deriving Codec

set_option simd.tableDir "Book/Frames" in
/-- Local exclusion queries in ticket order, starting with the first discarded ticket. -/
noncomputable def hints : Table Hint :=
  packed_table% "ticket-exclusions"

end OAI.Geometry.PlaneColoring.Pipes.Polish

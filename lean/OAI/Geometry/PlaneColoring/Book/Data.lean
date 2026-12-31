module
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
These tables implement the frame, pipe, spine and stabilizer operations used in `Book.Core`.
-/

set_option simd.tableDir "Book/Frames"

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Book.Data
open SIMD

noncomputable def color : Table (BitVec 6) := packed_table% "color-action"

noncomputable def inv : Table (BitVec 10) := packed_table% "inverse"

noncomputable def lo : Table (BitVec 10) := packed_table% "compose-low"

noncomputable def hi : Table (BitVec 10) := packed_table% "compose-high"

noncomputable def l : Table (BitVec 6) := packed_table% "left-palette"

noncomputable def r : Table (BitVec 6) := packed_table% "right-palette"

noncomputable def near : Table (BitVec 6) := packed_table% "near-palette"

noncomputable def hot : Table (BitVec 2) := packed_table% "hot-sides"

noncomputable def recv : Table (BitVec 10) := packed_table% "received-tokens"

noncomputable def spent : Table (BitVec 10) := packed_table% "spent-tokens"

noncomputable def back : Table (BitVec 12) := packed_table% "return-pipe"

noncomputable def nextG : Table (BitVec 11) := packed_table% "next-frame"

noncomputable def pal : Table (BitVec 6) := packed_table% "target-palette"

noncomputable def sp : Table (BitVec 7) := packed_table% "pipe-spine"

noncomputable def pivot : Table (BitVec 12) := packed_table% "pivot-pipe"

noncomputable def spineG : Table (BitVec 11) := packed_table% "spine-frame"

noncomputable def offset : Table (BitVec 12) := packed_table% "stabilizer-offset"

noncomputable def perm : Table (BitVec 10) := packed_table% "stabilizer-action"

end OAI.Geometry.PlaneColoring.Book.Data

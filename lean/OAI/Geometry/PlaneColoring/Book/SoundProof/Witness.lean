module

public import OAI.Geometry.PlaneColoring.Book.Core
meta import OAI.Tactic.SIMD.PackedTable

/-! Witnesses for the configuration lookup tables. -/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Book.SoundProof
open SIMD

set_option simd.tableDir "Book/Frames"

/-- The token pairs received by a pipe, in increasing order and padded with zeros. -/
noncomputable def tokenTable : Table (Mask × Mask × Mask) :=
  packed_table% "token-slots"

/-- The side and stabilizer taking an active pipe to a pivot of its spine. -/
noncomputable def orient : Table (Bool × GI) :=
  packed_table% "pivot-orientation"

/-- The valid pipes in increasing order of their configuration keys. -/
noncomputable def listed : Table Q :=
  packed_table% "ordered-pipes"

/-- The index of each valid pipe in `listed`. -/
noncomputable def ordinal : Table (BitVec 12) :=
  packed_table% "pipe-ranks"

end OAI.Geometry.PlaneColoring.Book.SoundProof

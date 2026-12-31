module

public import OAI.Geometry.PlaneColoring.Sixfold.Atlas.TileQuery
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
# The concrete sixfold tile atlas

The flags and palette masks are indexed by tile. The word and ban keys are
indexed by halves. Equal ban sets share an entry in `bans`.

`Sixfold.TileVerdict` proves the atlas is sound.
-/

set_option simd.tableDir "Tile"

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Sixfold

open SIMD

namespace AtlasData

noncomputable def flags : Table (BitVec 13) := packed_table% "flags"

noncomputable def required : Table (BitVec 64) := packed_table% "required"

noncomputable def absent : Table (BitVec 64) := packed_table% "absent"

noncomputable def words : Table (BitVec 36) := packed_table% "words"

noncomputable def banKey : Table (BitVec 18) := packed_table% "banKey"

noncomputable def bans : Table (BitVec 64) := packed_table% "bans"

end AtlasData

noncomputable def atlas : Atlas where
  n := table_count% AtlasData.flags
  flags := AtlasData.flags
  required := AtlasData.required
  absent := AtlasData.absent
  words := AtlasData.words
  banKey := AtlasData.banKey
  bans := AtlasData.bans

def tileQuery {s : FiniteModel.Stage} (x : Wheel.Atoms s) : Prop := atlas.Goal x

end OAI.Geometry.PlaneColoring.Sixfold

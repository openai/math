module

public import OAI.Geometry.PlaneColoring.Book.Core
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
A finite enumeration of the frames stabilizing each of the four local types.
-/

set_option simd.tableDir "Book/Incidences"

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open SIMD

abbrev SymId := BitVec 7

noncomputable def symTable : Table GI := packed_table% "sym"

noncomputable def symIdTable : Table SymId := packed_table% "sym-inverse"

def sym (t : Ty) (k : SymId) : GI := symTable.row (t ++ k).toNat

def symId (t : Ty) (g : GI) : SymId := symIdTable.row (g ++ t).toNat

/-- Every stabilizer element appears, at a small index except for type T. -/
def SymCheck : Prop :=
  ∀ (t : Ty) (g : GI), g.stab t →
    sym t (symId t g) = g ∧ (t = 2 ∨ (symId t g).toNat < 16)

end OAI.Geometry.PlaneColoring.Book.AtlasProof

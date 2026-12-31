module

public import OAI.Geometry.PlaneColoring.Pipes.Layer
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
To choose a pipe in the SAT encoding, start at the root for its type and follow
the tree links to a Book index. Each node records peg values shared by all
leaves below it.
-/

set_option simd.tableDir "Book/Frames"

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Tree
open Book SIMD

abbrev Node := BitVec 13

def root (t : Ty) : Node := 2047#11 ++ t

def leaf (p : Q) : Node := 0#1 ++ p

def splits (n : Node) : Bool := n.msb

structure Links where
  ok : Bool
  ty : Ty
  parent : Node
  lo : Node
  hi : Node
deriving Codec

noncomputable def linksTable : Table Links := packed_table% "tree-links"

noncomputable def factsTable : Table (BitVec 64) := packed_table% "tree-facts"

noncomputable section

def links (n : Node) : Links := linksTable.row n.toNat

/-- Facts common to this subtree: bitmap of pegs known false or true
(`u`), at here or far layer (`f`). In three pieces for efficient access. -/
def chunk (n : Node) (f u : Bool) (k : BitVec 2) : BitVec 64 :=
  factsTable.row (k ++ BitVec.ofBool u ++ BitVec.ofBool f ++ n).toNat

def pin (n : Node) (f : Bool) (p : Peg) (u : Bool) : Prop :=
  p < 171 ∧
  (chunk n f u (p.extractLsb' 6 2)).getLsbD (p.extractLsb' 0 6).toNat

end
end OAI.Geometry.PlaneColoring.Pipes.Tree

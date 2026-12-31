module

public import OAI.Geometry.PlaneColoring.Fan.Bits

/-!
# Format of the Sixfold tile atlas

A *tile* specifies a joint observation in the wheel, at some number
(`count`) of phases in span <1. It can specify

* the presence or absence of letters and residue pairs,
* ordinariness or regularity of phases,
* word samples (possibly partial),
* conditions on the cluster support, namely absence of letters and/or
  unanimous colors in slots.

Tables store a collection of these. Only the observations given by **actual**
table row contents matter (no assumption on how the tables were generated).
Tile certificate theorem: none of them can occur.

-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open SIMD FiniteModel Fan

/-- Compressed atlas. Use accessors below.
Row = tile id. The two half-tables give data for each one-sided
cluster of each phase in an observation.
-/
structure Atlas where
  n : Row
  /-- Phase count and ordinary / regular requirements. -/
  flags : Table (BitVec 13)
  /-- Presence (resp. absence) of letters (pair/triple bits)
  and residues (complement bits). -/
  required : Table (BitVec 64)
  absent : Table (BitVec 64)
  /-- Samples at each half. -/
  words : Table (BitVec 36)
  /-- Supply bans, dictionary key. -/
  banKey : Table (BitVec 18)
  bans : Table (BitVec 64)

namespace Atlas

def count (T : Atlas) (r : Row) : J := (T.flags.row r.toNat).extractLsb' 0 3
def ord (T : Atlas) (r : Row) : BitVec 5 := (T.flags.row r.toNat).extractLsb' 3 5
def reg (T : Atlas) (r : Row) : BitVec 5 := (T.flags.row r.toNat).extractLsb' 8 5
def pos (T : Atlas) (r : Row) := T.required.row r.toNat
def neg (T : Atlas) (r : Row) := T.absent.row r.toNat

/-- Half indexing. Multiphase rows a prefix, with extra space. -/
def index (T : Atlas) (r : Row) (j : J) (t : Bool) :=
  let a := if j = 0 then r else T.n + (r <<< 2) + (j - 1).setWidth 32
  (a ++ BitVec.ofBool t).toNat

/-- Packed word. -/
abbrev Wd := BitVec 36

def field (w : Wd) (k : J) : Mask :=
  (w >>> (6#6 * k.setWidth 6).toNat).extractLsb' 0 6

/-- Each field for k<6 the required sample letter there (zero unrestricted). -/
def pick (T : Atlas) (r : Row) (j : J) (t : Bool) : Wd :=
  T.words.row (T.index r j t)

def key (T : Atlas) (r : Row) (j : J) (t : Bool) :=
  T.banKey.row (T.index r j t)

/-- Supply bans in slot k: absent letters (pair/triple bits),
required unanimity (singleton bits). -/
def ban (T : Atlas) (r : Row) (j : J) (t : Bool) (k : J) :=
  T.bans.row (T.key r j t ++ k).toNat

end Atlas

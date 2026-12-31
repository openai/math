module

public import OAI.Geometry.PlaneColoring.Book.Base
public import OAI.Geometry.PlaneColoring.Book.AtlasProof.Symmetry
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
Witness tables for the incidence and coverage checks for the square atlas.
-/

set_option simd.tableDir "Book/Incidences"

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open SIMD

/-! ### Bar incidence -/

/-- Deduplication key and payload for costly frame calculations. -/
structure Fare where
  p : Q
  sp : Spine
  ord : BitVec 3
  nearG : GI
  farG : GI
  near : Orient
  far : Orient
deriving Codec

noncomputable def countTable : Table (BitVec 4) := packed_table% "count"

noncomputable def offerTable : Table Orient := packed_table% "offer"

noncomputable def ordTable : Table (BitVec 3 × BitVec 3) := packed_table% "ord"

noncomputable def prefixTable : Table BarId := packed_table% "prefix"

noncomputable def fares : Table Fare := packed_table% "fare"

noncomputable def fareIds : Table (BitVec 15) := packed_table% "ref"

/-! ### Pair paths -/

abbrev Bits := BitVec 18
abbrev OrbitId := BitVec 16

structure Hole where
  i : Ix
  g : GI
  e : GapI
  f : GapI
deriving Codec

structure Flags where
  forbid : Bits
  need : Bits
deriving Codec

structure Orbit where
  pair : Pair
  last : BitVec 2
deriving Codec

structure Project where
  key : OrbitId
  g : GI
  swap : Bool
deriving Codec

structure Projects where
  at0 : Project
  at1 : Project
  at2 : Project
  at3 : Project
deriving Codec

noncomputable def holes : Table Hole := packed_table% "hole"

noncomputable def flagsTable : Table Flags := packed_table% "flags"

noncomputable def bitsTable : Table Bits := packed_table% "bits"

noncomputable def orbits : Table Orbit := packed_table% "orbit"

noncomputable def projects : Table Projects := packed_table% "projects"

/-! ### Ticket transfer -/

structure Reframe where
  root : Ix
  swap : Bool
  g : GI
deriving Codec

structure Dead where
  i : Ix
  mask : Mask
deriving Codec

/-- Largest square table. Base rows first; then rows eliminated by path
consistency; finally 108 rows eliminated by Queen. -/
noncomputable def source : Table Square := packed_table% "all"

noncomputable def dead : Table Dead := packed_table% "dead"

noncomputable def dedup : Table (SqId × Reframe) := packed_table% "map"

end OAI.Geometry.PlaneColoring.Book.AtlasProof

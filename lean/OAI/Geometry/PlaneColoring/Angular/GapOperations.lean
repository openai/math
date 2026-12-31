module

public import OAI.Geometry.PlaneColoring.Angular.Tune

/-! Scalar gap operations for the sweeps. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

/-- Integer-step gap code. -/
def exactGap (i : SlotId) : GapI := i ++ 0#1

/-- Open-interval gap code. -/
def openGap (i : SlotId) : GapI := i ++ 1#1

def isOpenGap (d : GapI) : Bool := d.getLsbD 0

def sextant (d : GapI) : SlotId := d.extractLsb' 1 3

def cell (d : GapI) (side : Bool) : SlotId :=
  if side || isOpenGap d then sextant d else if d == 0 then 5 else sextant d - 1

/-- Add codes mod 12. -/
def addCode (d e : GapI) : GapI :=
  let s := d.setWidth 5 + e.setWidth 5
  if s.ult 12 then s.setWidth 4 else s.setWidth 4 + 4

/-- Shift by an integer step. -/
def shiftGap (d : GapI) (i : SlotId) : GapI :=
  addCode d (exactGap i)

def reflectGap (rev : Bool) (d : GapI) : GapI :=
  if rev then d.flip else d

/-- Feasibility of gaps 0→1, 1→2, 0→2. -/
def feasible (d e f : GapI) : Bool :=
  let s := addCode d e
  let r := if s == 0 then 11 else s-1
  d.valid && e.valid && (s == f || (isOpenGap d && isOpenGap e && (s+1 == f || r == f)))

structure Cells where
  a : SlotId
  b : SlotId
deriving DecidableEq, Repr, Inhabited, Codec

namespace Params
variable {K A M : Type} (p : Params K A M)

def cells (k : K) (z : Zone) (side : Bool) : Cells :=
  ⟨if p.useA k then cell z.da side else 0,
   if p.useB k then cell z.db side else 0⟩

def openZone (k : K) (c : Cells) : Zone :=
  ⟨if p.useA k then openGap c.a else 0,
   if p.useB k then openGap c.b else 0⟩

def shiftZone (k : K) (z : Zone) (i : SlotId) : Zone :=
  ⟨if p.useA k then shiftGap z.da i else 0,
   if p.useB k then shiftGap z.db i else 0⟩

def validZone (k : K) (z : Zone) : Bool :=
  if p.useB k then feasible (p.pins k) z.db z.da
  else (if p.useA k then z.da.valid else z.da == 0) && z.db == 0

/-- Pair compatibility, assuming zone validity. -/
def compat (k : K) (z : Zone) (d : GapI) (z' : Zone) : Bool :=
  d.valid &&
    (!p.useA k || feasible z.da d z'.da) &&
    (!p.useB k || feasible z.db d z'.db)

end Params

end OAI.Geometry.PlaneColoring.Angular

module

public import OAI.Tactic.FiniteModel.Basic
public import OAI.Geometry.PlaneColoring.PaletteMaskOperations

/-!
# Encoding convention for Fan

Used to express clause instances over an ambient mesh. Directions and
bins use the cyclic order induced by unsigned order on valid codes.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan

open FiniteModel

abbrev C := BitVec 3
abbrev Mask := BitVec 6

/-- Singleton mask. Intended for c < 6. -/
def single (c : C) : Mask := maskOne c

def pair (a b : C) : Mask := single a ||| single b

def Mask.has (p : Mask) (c : C) : Bool := p &&& single c != 0
def Mask.subset (p q : Mask) : Bool := p &&& q == p
def Mask.disj (p q : Mask) : Bool := p &&& q == 0

def maskBit (p : Mask) (i : Nat) : C := (p.extractLsb' i 1).setWidth 3

def Mask.card (p : Mask) : C := maskCount p

abbrev J := BitVec 3
def h (l : Lot) : J := l.extractLsb' 0 3
def cap (l : Lot) : C := l.extractLsb' 3 3
/-- A palette has size at most `cap`; `no3` disallows triple blockers. -/
def no3 (l : Lot) : Bool := l.extractLsb' 6 1 != 0
def moving (l : Lot) : BitVec 5 := l.extractLsb' 7 5

def validLot (l : Lot) : Prop :=
  1 ≤ h l ∧ h l ≤ 5 ∧ 4 ≤ cap l ∧ cap l ≤ 6

def width (l : Lot) : C := if cap l < 5 ∨ no3 l then 2 else 3

def pal (l : Lot) (p : Mask) : Prop := 1 ≤ p.card ∧ p.card ≤ width l
def multi (l : Lot) (p : Mask) : Prop := 2 ≤ p.card ∧ p.card ≤ width l

def fixedPhase (l : Lot) (j : J) : Prop := moving l &&& ((1#5) <<< j.toNat) = 0

/-- Direction. High: sector k < 6; low: phase j < h. -/
abbrev D := BitVec 6
def dir (k j : J) : D := k ++ j
def D.k (d : D) : J := d.extractLsb' 3 3
def D.j (d : D) : J := d.extractLsb' 0 3
def D.ok (d : D) (l : Lot) : Prop := d < 48 ∧ d.j < h l
def D.opp (d : D) : D := if d < 24 then d + 24 else d - 24

/-- Reverse direction if `t` is true. -/
def D.flip (d : D) (t : Bool) : D := if t then d.opp else d
def D.rot (d : D) : D := if d < 40 then d + 8 else d - 40
def D.rotBack (d : D) : D := if d < 8 then d + 40 else d - 8
def D.next (d : D) (l : Lot) : D :=
  if d.j + 1 < h l then d + 1 else dir d.rot.k 0
def D.prev (d : D) (l : Lot) : D :=
  if d.j = 0 then dir d.rotBack.k (h l - 1) else d - 1
def D.fixed (d : D) (l : Lot) : Prop := d.ok l ∧ fixedPhase l d.j

/-- Bin = exact perpendicular to d, or following open gap. -/
abbrev Bin := BitVec 7

def D.even (d : D) : Bin := d ++ 0#1
def D.gap (d : D) : Bin := d ++ 1#1
def Bin.dir (b : Bin) : D := b.extractLsb' 1 6
def Bin.gap (b : Bin) : Bool := b.extractLsb' 0 1 == 1
def Bin.ok (b : Bin) (l : Lot) : Prop := b.dir.ok l
def Bin.opp (b : Bin) : Bin := if b < 48 then b + 48 else b - 48

/-- b strictly in semicircle after a (between a and a.opp). -/
def Bin.inner (a b : Bin) : Prop :=
  if a < 48 then a < b ∧ b < a + 48 else a < b ∨ b < a - 48

/-- Fuzzy-half range. True sense = +1. -/
def D.fuzzy (d : D) (t : Bool) (b : Bin) : Prop :=
  d.even.inner b ∨ b = (if t then d.opp else d).even

/-- Position vector, little-endian nibbles representing [-8,7] offsets. -/
abbrev V := BitVec 40

def rootV : V := 0x8888888888

def V.a (v : V) (i : Nat) : BitVec 4 := v.extractLsb' (8*i) 4
def V.b (v : V) (i : Nat) : BitVec 4 := v.extractLsb' (8*i+4) 4

/-- Position is fixed across slots (sufficient test). -/
def V.fixedAt (v : V) (l : Lot) (i : Nat) : Prop :=
  (moving l).extractLsb' i 1 = 0 ∨ v.extractLsb' (8*i) 8 = 0x88
def V.fixed (v : V) (l : Lot) : Prop :=
  v.fixedAt l 0 ∧ v.fixedAt l 1 ∧ v.fixedAt l 2 ∧ v.fixedAt l 3 ∧ v.fixedAt l 4

def SafeCoeff (z : BitVec 4) : Prop := z ≠ 0 ∧ z ≠ 15
def V.safeAt (v : V) (i : Nat) : Prop := SafeCoeff (v.a i) ∧ SafeCoeff (v.b i)
/-- Room to take any one step. -/
def V.safe (v : V) : Prop :=
  v.safeAt 0 ∧ v.safeAt 1 ∧ v.safeAt 2 ∧ v.safeAt 3 ∧ v.safeAt 4

theorem rootV_safe : rootV.safe := by
  unfold V.safe V.safeAt SafeCoeff
  decide

def offset (k : J) : V :=
  if k = 0 then 1 else if k = 1 then 16 else if k = 2 then 15 else
  if k = 3 then -1 else if k = 4 then -16 else -15

def V.step (v : V) (d : D) : V :=
  v + (offset d.k <<< (d.j ++ 0#3).toNat)

end OAI.Geometry.PlaneColoring.Fan

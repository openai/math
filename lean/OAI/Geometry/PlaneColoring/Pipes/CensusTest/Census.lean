module

public import OAI.Geometry.PlaneColoring.Pipes.Wire
public import OAI.Geometry.PlaneColoring.Pipes.Tree

/-!
# SAT encoding of the pipe census

We read a standard signature at the root and exclude each indexed pipe pattern.
Matching bytes and words of the layer code lets these exclusions share clauses.
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.CensusTest
open Fan Book Tree FiniteModel

structure CensusSig (s : Stage) extends Wire.WireSig s where
  std : s.Slot → Ty → Prop
  byte : s.Slot → Bool → BitVec 5 → BitVec 8 → Prop
  word : s.Slot → Bool → BitVec 2 → BitVec 64 → Prop

def pos (f : Bool) : V := if f then rootV.step 0 else rootV

def side (f : Bool) : D := if f then 24 else 0

def byteAt (w : BitVec 64) (i : BitVec 3) : BitVec 8 :=
  (w >>> (i ++ 0#3).toNat).extractLsb' 0 8

def sign (b : Bool) (P : Prop) : Prop := if b then P else ¬P

variable {s : Stage}

def same (x : CensusSig s) (i : s.Slot) (q : Q) (f : Bool) : Prop :=
  ∀ k, k < 3 → x.word i f k (chunk (leaf q) f true k)

structure Rules (x : CensusSig s) : Prop where
  wire : Wire.Rules x.toWireSig
  next (t : Ty) (a b : C) : a < 6 → b < 6 →
    s.All fun i => x.std i t → sign (t.next a b) (x.next i rootV a b)
  pal (t : Ty) (a : C) : a < 6 →
    s.All fun i => x.std i t → sign (t.pal.getLsbD a.toNat) (x.M i rootV a)
  mark (t : Ty) (a : C) : a < 6 →
    s.All fun i => x.std i t → sign (t.mark.getLsbD a.toNat) (x.mark i rootV a)

  byte (f : Bool) (j : BitVec 5) (v : BitVec 8) :
    s.All fun i =>
      (∀ b : BitVec 3, j ++ b < 171 →
        sign (v.getLsbD b.toNat) (x.bit i (pos f) (side f) (j ++ b))) →
      x.byte i f j v
  word (f : Bool) (k : BitVec 2) (w : BitVec 64) :
    s.All fun i =>
      (∀ j : BitVec 3, x.byte i f (k ++ j) (byteAt w j)) →
      x.word i f k w
  exclude (q : Q) : q.valid →
    s.All fun i => ¬ (same x i q false ∧ (q.on → same x i q true))

def Query (x : CensusSig s) : Prop :=
  s.Check 4 (fun _ => 105) (fun _ => 0) (fun _ => True)
    (fun t i => ¬ x.std i (t.setWidth 2))

end OAI.Geometry.PlaneColoring.Pipes.CensusTest

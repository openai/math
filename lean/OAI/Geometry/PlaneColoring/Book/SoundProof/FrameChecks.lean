module

public import OAI.Geometry.PlaneColoring.Book.Core
public import OAI.Geometry.PlaneColoring.PaletteMaskOperations

/-!
Checks for Book frame indices and signatures.

Composition uses two small LUTs. Verify each as a separate
left-multiplication step, for low then high part of the multiplier.
For comparing signatures we use a fingerprint of the complete turned
signature, also convenient for checking pipe uniqueness later.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.SoundProof

abbrev C := BitVec 3

def six (P : C → Prop) : Prop := P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5

def pack {w} (f : C → BitVec w) : BitVec (w+w+w + (w+w+w)) :=
  (f 0 ++ f 1 ++ f 2) ++ (f 3 ++ f 4 ++ f 5)

/-- Read the action on color i from the action on its singleton mask. -/
def image (g : GI) (i : C) : C :=
  let m := g.color (maskOne i)
  BitVec.ofBool (m &&& 48 != 0) ++
    BitVec.ofBool (m &&& 12 != 0) ++ BitVec.ofBool (m &&& 42 != 0)

def frameKey (g : GI) : BitVec 19 :=
  pack (image g) ++ BitVec.ofBool g.rev

def Product (x g h : GI) : Prop :=
  x.rev = (g.rev ^^ h.rev) ∧
    six fun i => image x i = image g (image h i)

/-- Blend the low factor into the multiplier on the right. -/
def row (k : BitVec 5) (h : GI) : BitVec 10 :=
  Data.lo.row (h.rank ++ k).toNat

def stepLo (k : BitVec 5) (h : GI) : GI :=
  row k h ++ h.orient

def stepHi (k : BitVec 5) (z : BitVec 1) (x : GI) : GI :=
  Data.hi.row (x.rank ++ k).toNat ++ (z ^^^ x.orient)

def factorLo (k : BitVec 5) : GI := 0#5 ++ k ++ 0#1

def factorHi (k : BitVec 5) (z : BitVec 1) : GI :=
  ((0#5 ++ k) * 24#10) ++ z

/-- Turned signature's next relation. -/
def next (g : GI) (t : Ty) (i j : C) : Bool :=
  let x := image g.inv i
  let y := image g.inv j
  if g.rev then t.next y x else t.next x y

def sigKey (g : GI) (t : Ty) : BitVec 48 :=
  g.color t.pal ++ g.color t.mark ++
    pack (fun i => pack (fun j => BitVec.ofBool (next g t i j)))

structure FrameChecks : Prop where
  base : ∀ g : GI,
    -- permutation
    six (fun i => (image g i).toNat < 6 ∧ image g.inv (image g i) = i) ∧
    -- inverse, identity
    g.inv.valid ∧ g.inv.rev = g.rev ∧
    (g = 0 → g.rev = false ∧ six (fun i => image g i = i)) ∧
    -- injectivity
    (g.toNat + 1 < 1440 → frameKey g < frameKey (g+1)) ∧
    -- factors
    (let k := GI.factor g.rank
     k.1 < 30 ∧ k.2 < 24 ∧ Product g (factorHi k.1 g.orient) (factorLo k.2))
  colors : ∀ (g : GI) (m : Mask),
    six fun i => (g.color m).getLsbD (image g i).toNat = m.getLsbD i.toNat
  low : ∀ (h : GI) (k : BitVec 5), k < 24 →
    (stepLo k h).rank = row k h ∧ (stepLo k h).orient = h.orient ∧
    Product (stepLo k h) (factorLo k) h
  high : ∀ (x : GI) (k : BitVec 5) (z : BitVec 1), k < 30 →
    (stepHi k z x).valid ∧ Product (stepHi k z x) (factorHi k z) x
  stab : ∀ (g : GI) (t : Ty),
    g.stab t ↔ g.valid ∧ sigKey g t = sigKey 0 t

end OAI.Geometry.PlaneColoring.Book.SoundProof

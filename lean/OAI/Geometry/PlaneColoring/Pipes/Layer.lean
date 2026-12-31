module
public import OAI.Geometry.PlaneColoring.Fan.Bits
public import OAI.Geometry.PlaneColoring.Book.Core

/-!
# Layers

A layer is the data of a pipe at one end, including the pipe-wide
'on' and 'near' fields. To mediate between different finite checks,
we use a simple bit-vector encoding, accessed at individual "pegs".
Here we give the functions computing these words on indexed pipes.
-/

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes
open Book
open Fan (C single)

abbrev Layer := BitVec 171
abbrev Peg := BitVec 8

namespace Layer

def bit (w : Layer) (i : Peg) : Bool := w.getLsbD i.toNat

def next (a b : C) : Peg := 0#2 ++ a ++ b
def recv (p : Mask) : Peg := 1#2 ++ p
def mono (k : C) (a : C) : Peg := 2#2 ++ k ++ a
def hot (t : Bool) : Peg := if t then 169 else 168
def on : Peg := 170

/-- Signature data occupy the next, pal and mark pegs. -/
def sigPart (i : Peg) : Bool := i.ult 64 || (!(i.ult 128) && i.ult 144)

def pack (successor : BitVec 64) (pay : BitVec 64) (pal mark l r near : Mask)
    (heat : BitVec 2) (on : Bool) : Layer :=
  ((((BitVec.ofBool on ++ heat) ++ near.setWidth 8 ++ r.setWidth 8) ++
     l.setWidth 8 ++ mark.setWidth 8 ++ pal.setWidth 8) ++ pay) ++ successor

noncomputable section

/-- Index of a singleton. -/
def code (m : Mask) : C :=
  if m == 1 then 0 else if m == 2 then 1 else if m == 4 then 2 else
  if m == 8 then 3 else if m == 16 then 4 else 5

/-- Effect of a GI permutation on a color code. -/
def pc (g : GI) (c : C) : C := code (g.color (single c))

def edge (g : GI) (i j : C) : BitVec 64 :=
  1#64 <<< (pc g i ++ pc g j).toNat

/-- Packed next relation, transformed by a permutation. -/
def necklace (g : GI) (t : Ty) : BitVec 64 :=
  if t.crown then
    (edge g 0 1 ||| edge g 1 2 ||| edge g 2 3) |||
      if t == 0 then edge g 3 0 else edge g 3 4 ||| edge g 4 0
  else 0

def here (p : Q) : Layer :=
  pack (necklace 0 p.ty) p.recv p.ty.pal p.ty.mark p.l p.r p.near p.hot p.on

/-- Far end data, still in the original frame. Zero for inactive pipes. -/
def there (p : Q) : Layer :=
  if p.on then
    let q := p.back
    let g := p.g
    pack (necklace g q.ty) p.spent (g.color q.ty.pal) (g.color q.ty.mark)
      (g.color q.l) (g.color q.r) p.near q.hot true
  else 0

end
end Layer
end OAI.Geometry.PlaneColoring.Pipes

module
public import OAI.Geometry.PlaneColoring.Book.Core

/-!
Squares in the Book represented at census by tickets.

Active case: the bottom edge is our pivot. Legs (`a`, `b`) go vertically
from bottom to top, and (`c`, `e`) are readings of the top edge from left,
resp. right end (included when the corresponding leg is active). These four
indices are read in *corner* frames obtained by transporting the pivot's
frame along the bottom edge and active legs. See `Ticket.square`.

Quiet case: only bottom-left reached, and (`a`, `b`) its pipes in axis order.
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes
open Book SIMD

def quietTag (t : Ty) : Spine := 90 + t.setWidth 7

structure Ticket where
  d : GapI
  sp : Spine -- quietTag, or pivot spine
  a : Q
  b : Q
  c : Q -- 0 for absent
  e : Q -- 0 for absent
deriving DecidableEq, Repr, Inhabited, Codec

namespace Ticket

def absent : Corner := ⟨false, 0, 0, 0⟩

def square (t : Ticket) : Square :=
  if t.sp.valid then
    let p := t.sp.pivot false
    ⟨t.d,
     ⟨true, 0, p, t.a⟩,
     ⟨true, p.g, p.back, t.b⟩,
     if t.a.on then ⟨true, t.a.g, t.c, t.a.back⟩ else absent,
     if t.b.on then ⟨true, p.g.comp t.b.g, t.e, t.b.back⟩ else absent⟩
  else ⟨t.d, ⟨true, 0, t.a, t.b⟩, absent, absent, absent⟩

abbrev Row := BitVec 18

end Ticket
end OAI.Geometry.PlaneColoring.Pipes

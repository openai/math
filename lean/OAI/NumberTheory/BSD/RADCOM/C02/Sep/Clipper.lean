module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Hall
public import OAI.NumberTheory.HeckeWeil.AR.Call

/-!
# Input to segment construction

A `Clipper` is a point on `D` slots. Consider its repetitions versus
their transforms by requested gates and the transpose. We require
two-point estimates robust to clipping within distance 10 in order
from a common center. The estimates are framed in terms of calls,
so can be applied also after repeating further.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil G AR

variable {X : Type*} [BT X]

def trim (z x : X) : X :=
  (x ⊓ shift z 10) ⊔ shift z (-10)

def both (x y : X) (s : ℝ) : ℝ :=
  call x y s + call y x s

namespace Hall

variable (H : Hall)

def response (D k : Slots) (B : H.Pt D) (g : (k.prod D).GLQ) : ℝ → ℝ :=
  both (H.rep k B) (H.rows.mix (k.prod D) g (H.rep k B))

structure Clipper (q : Request) (B : H.Pt (fins q.D)) : Prop where
  capped : Capped B
  upper (j) {Y : Type 1} [BT Y] (x y z : Y) :
    both x y = H.response (fins q.D) (fins (q.tests j).k) B (q.tests j).g →
    dist (trim z x) (trim z y) ≤ eps q.p / 2 + fee q.D (q.tests j).k
  lower {Y : Type 1} [BT Y] (x y z : Y) :
    both x y = H.response (fins q.D) (fins q.D) B (transpose q.D) →
    both x z = both x y →
    both y z = both x y →
    0.18 ≤ dist (trim z x) (trim z y)

end Hall

/-- A clipper suffices to witness separation. -/
class SegmentAPI : Prop where
  segment {H : Hall} {q : Request} {B : H.Pt (Hall.fins q.D)} :
    H.Clipper q B → Nonempty (H.Witness q)

end OAI.NumberTheory.BSD.RADCOM.Sep

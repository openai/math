module

public import OAI.Geometry.PlaneColoring.Book.Core

/-!
# Finite spine orientations

An orientation specifies a way to see a given active pipe at a side of
its spine. An active edge in a square, together with an orientation at one
endpoint, tells us which ray both endpoints see in a common direction.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Book
open SIMD

/-- A candidate orientation of an active edge, as seen from one side.
`g` takes the current coordinates to the relevant side coordinates. -/
structure Orient where
  r : Bool
  g : GI
deriving DecidableEq, Repr, Inhabited, Codec

def Fits (p : Q) (o : Orient) : Prop :=
  p.on ∧ o.g.stab p.ty ∧ o.g.q p = p.sp.pivot o.r

noncomputable section

namespace Square

def barSp (sq : Square) (i : Ix) (j : Bool) : Spine :=
  ((sq.corner i).pipe j).sp

/-- Transform from square coordinates to spine coordinates. -/
def barG (sq : Square) (i : Ix) (j : Bool) (o : Orient) : GI :=
  let A := (sq.barSp i j).g o.r
  A.comp (o.g.comp (sq.corner i).g.inv)

/-- Orientation at far endpoint. -/
def barFar (sq : Square) (i : Ix) (j : Bool) (o : Orient) : Orient :=
  let A := (sq.barSp i j).g (!o.r)
  let h := (sq.barG i j o).comp (sq.corner (otherIx i j)).g
  ⟨!o.r, A.inv.comp h⟩

/-- Gap at endpoint, from pivot to other axis in corner coordinates. -/
def barGap (sq : Square) (i : Ix) (j : Bool) : GapI :=
  if j then (sq.gap i).flip else sq.gap i

def barQ (sq : Square) (i : Ix) (j : Bool) (o : Orient) : Q :=
  o.g.q ((sq.corner i).pipe (!j))

/-- Ray in the other axis direction. -/
def bar (sq : Square) (i : Ix) (j : Bool) (o : Orient) : Ray :=
  let d := o.g.gap (sq.barGap i j)
  let q := sq.barQ i j o
  let q' := sq.barQ (otherIx i j) j (sq.barFar i j o)
  if o.r then ⟨sq.barSp i j, d.opp, q', q⟩
  else ⟨sq.barSp i j, d, q, q'⟩

end Square

end
end OAI.Geometry.PlaneColoring.Book

module

public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.Place.Defs

/-!
# Compatibility of places with arithmetic functors

This is a property, no extra data.
We include preservation of ideals via all links; a consequence of
compatibility with twists. This gives explicit links on reductions.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Map

variable {A A' : AC} (F : Map A A')

structure BarePlaceLink (v : A.BarePlace) (w : A'.BarePlace) : Prop where
  n_eq : w.n = v.n
  twist (t : ℝ) {B B'} (l : F.Link B B') :
    ∃ l' : F.Link (v.tw t B) (w.tw t B'), l'.fiber = l.fiber
  ideal (t : ℝ) {X x} (l : F.C.Link X x) :
    l.relCut (v.ideal t X) (w.ideal t x)

variable {F} {v : A.BarePlace} {w : A'.BarePlace}

namespace BarePlaceLink

variable (h : F.BarePlaceLink v w) (t : ℝ) {X : A.C.Obj} {x : A'.C.Obj}

/-- Link the reductions at related places. -/
def red (l : F.C.Link X x) : F.C.Link ((v.red t).obj X) ((w.red t).obj x) :=
  l.quot (h.ideal t l)

theorem proj (l : F.C.Link X x) : l.relHom (h.red t l) (v.proj t X) (w.proj t x) :=
  l.rel_proj (h.ideal t l)

end BarePlaceLink

namespace Link

variable {B : A.Bundle} {B' : A'.Bundle}
variable (l : F.Link B B') (h : F.BarePlaceLink v w) (t : ℝ)

/-- Twisting both bundles, changing only the arithmetic link. -/
@[implicit_reducible] def tw : F.Link (v.tw t B) (w.tw t B') where
  obj := (h.twist t l).choose.obj
  fiber := l.fiber
  comm := by
    have g := (h.twist t l).choose.comm
    rw [(h.twist t l).choose_spec] at g
    exact g

abbrev red : F.C.Link (v.R t B) (w.R t B') :=
  h.red t l.obj

end Link

variable [A.Tensor] [A'.Tensor]

structure PlaceLink (F : Map A A') (v : A.Place) (w : A'.Place) : Prop
    extends F.BarePlaceLink v w where
  spec (t : ℝ) {B B'} (l : F.Link B B') {X X'} :
    l.fiber.relCut X X' →
    (l.red toBarePlaceLink t).relCut (v.spec t B X) (w.spec t B' X')

theorem PlaceLink.bare {v : A.Place} {w : A'.Place} (h : F.PlaceLink v w) :
    F.BarePlaceLink v w :=
  h.toBarePlaceLink

end Map
end OAI.NumberTheory.BSD.AC

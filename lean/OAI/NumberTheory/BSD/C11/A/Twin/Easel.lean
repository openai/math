module

public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.C11.A.Twin.Padder
public import OAI.NumberTheory.BSD.C11.A.Twin.Sheet

/-!
# Common generic fiber identifications

For simultaneous realizations we need to have all the cuts and arrows
(one word at a time) concretely transported to the generic category
of the outer limit. The path to get there matters for clarity/defect,
so we also track the identification in an intermediate neutral category.

If `b` is true, we allow padding: a spectator of rank 1 tensored on
before realizing. We intend to use this at the grading step, where
it simplifies alignment of shifts. If `b` is false (before grading),
things are especially simple: the pad functor is definitionally the
identity, and all the operations are just monoidal functor operations.
In particular, `via` has type `E.old.Link X n` in the false case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {D : Deck G} {I : Type}

/-- Seeing a source object in both neutral and generic outer categories,
with optional padding spectator of rank one (used when `b` is true). -/
structure Easel (b : Bool) (E : D.Shop I) (X : E.M.Obj) where
  pad : Padder E.M b
  n : E.N.Obj
  y : E.B.G.Obj
  via : (E.old.comp pad.functor).Link X n
  gen : E.view.Link n y

variable {b : Bool} {E : D.Shop I}
variable {X X' : E.M.Obj}

namespace Easel
variable (e : Easel b E X)

abbrev viaRaw : E.old.Link (e.pad.functor.obj X) e.n :=
  e.via.padRaw

def all : ((E.view.comp E.old).comp e.pad.functor).Link X e.y :=
  e.gen.comp e.via

abbrev allRaw : (E.view.comp E.old).Link (e.pad.functor.obj X) e.y :=
  e.all.padRaw

def image : X.Cut → e.y.Cut :=
  e.all.cut

abbrev tens (e' : Easel b E X') : Easel b E (X ⊗ₒ X') where
  pad := e.pad.tens e'.pad
  n := e.n ⊗ₒ e'.n
  y := e.y ⊗ₒ e'.y
  via := e.via.padTens e'.via
  gen := e.gen.tens e'.gen

abbrev sheet (s : Sheet X) : Easel b E s.obj where
  pad := e.pad
  n := E.N.copies s.idx e.n
  y := E.B.G.copies s.idx e.y
  via := e.via.copy s
  gen := .pi (fun _ : s.idx => e.gen)

/-- Given an iso to the source. -/
abbrev pre (i : X' ≅ₒ X) : Easel b E X' :=
  { e with via := e.via.pre i }

/-- Default choice. -/
abbrev root (E : D.Shop I) (X : E.M.Obj) (p : Padder E.M b) : Easel b E X where
  pad := p
  n := (E.old.comp p.functor).obj X
  y := E.view.obj ((E.old.comp p.functor).obj X)
  via := .mk (.refl _)
  gen := .mk (.refl _)

/-- Default unpadded choice. -/
abbrev bare (E : D.Shop I) (X : E.M.Obj) : Easel false E X :=
  root _ _ ⟨⟩

end Easel

end OAI.NumberTheory.BSD.C11

module

public import OAI.NumberTheory.BSD.C11.H.Dimension.RotFrame
public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AuxCurve
public import OAI.NumberTheory.BSD.C06.Decor.Form
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C03.Form.Transport
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C12.Recover
open C11 AG

abbrev Block (a : ℕ) := Fin (4*a) → ℤ

/-- Generic data in a realization. -/
structure Core (C : Stage) [C.Full] [C.Tensor] (a : ℕ) where
  /-- Unary space. -/
  S : LexChart
  /-- Pair space. -/
  T : LexChart
  [overS : Over Kalg S.X]
  [overT : Over Kalg T.X]
  marks : Fin (4*a) → Hom S.X (Curve auxCurve)
  p : Hom T.X S.X
  q : Hom T.X S.X
  lines : S.X.HasLines
  lines₂ : T.X.HasLines
  geometry : LexMod.ProductOK₂ Kalg p q

  /-- Neutral stage, underlying shared prefixes and rotation splitting. -/
  N : Stage
  [fullN : N.Full]
  [tensorN : N.Tensor]
  [flatN : N.TensorFlat]
  [volN : N.TensorVol]
  view : AddFun N C
  [exact_view : view.Exact]
  [vol_view : view.Vol]
  [mono_view : view.Monoidal]

  n : LexMod S N
  exact_n : n.Exact
  pos : 0 < n.base.vol
  fr : RotFrame a n.base
  u : Label n.base.Cut (Rot a)
  split : u.coboundary = fr.R

  F : LexMod S C
  l : LexMod.Link view n F
  H : LexMod T C
  xp : LexMod.XP₂ p q F F H
  exact_H : H.Exact

namespace Core

attribute [instance] overS overT fullN tensorN flatN volN exact_view vol_view mono_view

variable {C : Stage} [C.Full] [C.Tensor] {a : ℕ}
variable (c : Core C a)

/-- Character on the unary marks. -/
def x (t : Block a) : Hom c.S.X (Curve auxCurve) :=
  ∑ i, t i • c.marks i

/-- Sum on a pair of blocks. -/
def x₂ (t t' : Block a) : Hom c.T.X (Curve auxCurve) :=
  (c.x t).comp c.p + (c.x t').comp c.q

def theta (t : Block a) : Line c.S.X :=
  (Curve.θ auxCurve).pull (c.x t)

def theta₂ (t t' : Block a) : Line c.T.X :=
  (Curve.θ auxCurve).pull (c.x₂ t t')

/-- Link on base. -/
abbrev l₀ : c.view.Link c.n.base c.F.base :=
  c.l.link _

def Y : Label c.F.base.Cut (Roster a) :=
  c.l₀.label c.fr.Y

def U : Label c.F.base.Cut (Rot a) :=
  c.l₀.label c.u

def obs : Label (c.F.base ⊗ₒ c.F.base).Cut (Photo a) :=
  (c.l₀.tens c.l₀).label c.fr.obs

def obs₂ : Label c.H.base.Cut (Photo a) :=
  c.obs.iso c.xp.base.symm

end Core

namespace Core

variable {A : AC} [A.Tensor] {a : ℕ}
variable (c : Core A.G a)

/-- Pair test on joint observable events.
First condition: binary realization matches unary tensor, tested on base.
`price` is a real number (falls back to zero on non-good cuts).
As part of a Realization these event cuts will be good, since
the projectors will operate integrally by the frame splitting. -/
structure PairTest (z z' : ℍ) (m m' : BLex.Form A c.F)
    (n : BLex.Form A c.H) : Prop where
  base : n.base.transport c.xp.base = m.base.tens m'.base
  exact_form : n.Exact
  price (t t' : Block a) (s : Set (Photo a)) (hs : MeasurableSet s) :
    (n.sec (c.theta₂ t t')).bundle.price
        ((c.H.label c.obs₂ (.ofVB (c.theta₂ t t').vb)).ev s) =
      ∫ p in s, ‖Photo.eval z z' t t' p‖^2 ∂c.obs₂.mass

/-- Shared prefix condition for two realizations at unit probe.

If the same cut from N is a strict and weak optimizer (in each realization,
at the same threshold), the call is at most that predicted by the
unary roster-norm score. -/
def Compare (m m' : BLex.Form A c.F) : Prop :=
  ∀ (t : Block a) (r : ℝ) (i : (c.n.sec (c.theta t)).Cut),
    let j := (c.l.link _).cut i
    let b := (m.sec (c.theta t)).bundle
    let b' := (m'.sec (c.theta t)).bundle
    j = b.strict r → j = b.weak r →
    j = b'.strict r → j = b'.weak r →
    b.call r ≤ ∫ y, max (‖Roster.eval 1 t y‖^2 - r) 0 ∂c.Y.mass

end Core
end OAI.NumberTheory.BSD.C12.Recover

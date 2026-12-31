module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup

/-!
# Arithmetic Gaussian lift requirements

In P1:
* ordinary entropy geometry, Definition realization:ordinary:
  see `Sky.Blue` plus `Sky.Mirror`;
* arithmetic Gaussian lift in this file: Definitions
  realization:g-lift and realization:RP:lift; here simultaneously
  at every multiplier.

`G.world f t`: the printing data on one collection of places,
at multiplier `√t`. Preservation of minimizers in the definition
(`G.mapsMin`) is in **probability units**; here rows have
dimension one. It is preservation in the full arithmetic ambient
generic cone.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open EN Arith

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R} (G : GLift N)
    {V : Type}

def world (f : V → R.Place) (t : PosReal) :
    PrintWorld (N.world f) (R.setup f) (G.regs t).toSGFun t where
  gen := G.gen t
  loc i := G.loc t (f i)

/-- The arithmetic Gaussian lift requirements. -/
class Good : Prop extends G.Sound where
  solar (t) (v : R.Place) {A} (x : State N.gen A) :
    v.canSun (G.gen t x) = G.loc t v (N.sun v x)
  restrict (t) {u v : R.Place} (h : v.SectorOf u) {A} (x : State (N.loc u) A) :
    u.res v (G.loc t u x) = G.loc t v (N.res v x)
  mapsMin {V : Type} (f : V → R.Place)
      (h : Pairwise fun i j => (f i).Coprime (f j)) (t) : (G.world f t).MapsMin

export Good (solar restrict mapsMin)

theorem ok [G.Good] (f : V → R.Place) (t) : (G.world f t).OK where
  neutral := G.neutral t
  wt := rfl
  height := G.height t
  sun i _ x := G.solar t (f i) x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift


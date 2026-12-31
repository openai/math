module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-! # Rational arrows and their graphs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B : R.Bundle) (f : Mor A.gen B.gen)

/-- Rational arrow. -/
def Rat : Prop := (A.bip B).Rational f.graph

/-- Saturated graph. -/
def graph : Sb (Langlands.bip A.obj B.obj) :=
  (A.bip B).sat f.graph

/-- Domain of definition for a rational arrow. -/
def domain (A B : R.Bundle) (f : Mor A.gen B.gen) : Sb A.obj :=
  bip.fst.push ((A.bip B).sat f.graph)

/-- Image of domain lattice. -/
def im : Sb B.obj := bip.snd.push (A.graph B f)

def src : Mor (A.graph B f).obj A.obj :=
  (A.graph B f).incl ≫ₐ bip.fst

def tgt : Mor (A.graph B f).obj B.obj :=
  (A.graph B f).incl ≫ₐ bip.snd


/-- Generic value of an arrow into a bundle. -/
def mapIn {D : R.C} (u : Mor D A.obj) : Mor (R.η D) A.gen :=
  R.η.map u ≫ₐ A.iso.hom

/-- Generic compatibility of two arrows. No fullness assumed. -/
def Roof {D : R.C} (u : Mor D A.obj) (w : Mor D B.obj) : Prop :=
  A.mapIn u ≫ₐ f = B.mapIn w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

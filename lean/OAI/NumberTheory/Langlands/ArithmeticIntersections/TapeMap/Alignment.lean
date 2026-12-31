module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# A tape isomorphism test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L}

/-- A comparison test for valid tapes. No condition on crossings needed. -/
structure Alignment (t u : Tape P L) where
  uses : t.uses = u.uses
  mult : t.mult = u.mult
  i w : IsoA (t.T w).obj (u.T w).obj
  j B w : IsoA (t.S B w).obj (u.S B w).obj
  ev B w : t.ev B w ≫ₐ (j B w).hom = (i w).hom ≫ₐ u.ev B w
  res B C w : t.res B C w ≫ₐ (j C w).hom = (j B w).hom ≫ₐ u.res B C w
  radT p v w : t.radT p v w ≫ₐ (i w).hom = (i v).hom ≫ₐ u.radT p v w
  radS p B v w : t.radS p B v w ≫ₐ (j B w).hom = (j B v).hom ≫ₐ u.radS p B v w

namespace Alignment

variable {t u : Tape P L} (x : Alignment t u)

abbrev src (w) : (t.T w).Cut → (u.T w).Cut :=
  ((t.T w).map (u.T w) (x.i w).hom).push

abbrev slot (B w) : (t.S B w).Cut → (u.S B w).Cut :=
  ((t.S B w).map (u.S B w) (x.j B w).hom).push

def label {G : Type} (l : t.Label G) : u.Label G where
  cell B w s := x.slot B w (l.cell B w s)

end Alignment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.FinPlace.Row
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Prime contact measure at a finite Galois level

Paper II `fc:O10:measure` item 1. The atoms lie over integral multiples
of the prime period. Positive multiples correspond to arithmetic
Frobenius powers, negative multiples to their inverses. We include
the terms of weight zero, e.g. the placeholder at the identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FinPlace

open ArithmeticIntersections

open _root_.MeasureTheory Multiplicative

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

def pitchPoint (j : ℤ) (g : Gal(K/ℚ)) : TimeGroup Gal(K/ℚ) :=
  (ofAdd (j * logPrime v.p), g)

variable [IsGalois ℚ K]

def pitchWeight (j : ℤ) (g : Gal(K/ℚ)) : ℝ :=
  Price.coeff v j 1 g

/-- Prime contact measure. -/
def primeLambda : Measure (TimeGroup Gal(K/ℚ)) :=
  Measure.sum fun j : ℤ =>
    ∑ g, ENNReal.ofReal (v.pitchWeight j g) • Measure.dirac (v.pitchPoint j g)

end OAI.NumberTheory.Langlands.FinPlace

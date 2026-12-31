module

public import OAI.NumberTheory.Langlands.SingularNumbers
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathScroll

/-!
# Canonical scrolls in arithmetic

Generic calls with slope scores; local calls using a single evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Arith

variable {R : Arith}

section
variable [Coherent R]

def Dress.hn (A : Dress R.B) : Score (Sb (R.gen A.obj)) :=
  Dress.ind (motive := fun a => Score (Sb (R.gen a.obj)))
    0 (fun X c => (Bundle.hn X).scale c)
    (fun _ _ x y => x.tensor y) A

def genScroll (W : Set R.Place) : Scroll (R.boundCat W) where
  law A B f := singLaw (Dress.hn (R := R) A) (Dress.hn (R := R) B) f.1

end

def locScroll [SlopeTensor R] (v : R.Place) [v.Central] (e : v.Eval) : Scroll v.L where
  law _ _ f := v.singLaw e f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

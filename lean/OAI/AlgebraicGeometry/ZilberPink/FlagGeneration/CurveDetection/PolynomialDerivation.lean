/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.Derivation.MapCoeffs
Copyright (c) 2024 Daniel Weber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Weber
-/

module

public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Coefficientwise derivation

Following Mathlib `Differential.mapCoeffs` in
`Mathlib.RingTheory.Derivation.MapCoeffs` (Daniel Weber).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open Polynomial

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
variable (d : Derivation ℚ A A)

set_option backward.isDefEq.respectTransparency false in
def polyD : Derivation ℚ A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

lemma coeff_polyD (p : A[X]) (i) : (polyD d p).coeff i = d (p.coeff i) := rfl

lemma polyD_X : polyD d X = 0 := by
  ext; simp [coeff_polyD, coeff_X, apply_ite d]

lemma polyD_C (x : A) : polyD d (C x) = C (d x) := by
  ext; simp [coeff_polyD, coeff_C, apply_ite d]

lemma derivative_polyD (p : A[X]) : derivative (polyD d p) = polyD d (derivative p) := by
  ext i
  simp [coeff_derivative, coeff_polyD, Derivation.leibniz, mul_comm]

lemma polyD_map {e : Derivation ℚ B B} (f : A →+* B) (h : ∀ x, e (f x) = f (d x))
    (p : A[X]) :
    polyD e (p.map f) = (polyD d p).map f := by
  ext
  rw [coeff_polyD, coeff_map, coeff_map, coeff_polyD,h]

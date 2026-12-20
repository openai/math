module

public import Mathlib.RingTheory.Derivation.Basic

/-! Canonical algebra/module instances used in absolute derivations.

`Derivation ℤ R R` depends on `Algebra ℤ R`; on some concrete
rings (e.g. localizations) Lean may prefer a noncanonical instance.
Use this abbreviation to get the same type as from declarations
at a variable ring. Where instance synthesis still has problems,
try locally giving high priority to `Ring.toIntAlgebra` and
`AddCommGroup.toIntModule`.
-/

@[expose] public section

abbrev OAI.AlgebraicGeometry.FunctionFieldBSD.ADer (R : Type*) [CommRing R] := Derivation ℤ R R

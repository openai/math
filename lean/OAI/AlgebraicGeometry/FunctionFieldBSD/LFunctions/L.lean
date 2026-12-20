module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Incomplete L-function

Variable z = p^{1-s}. Via moments over finite fields, using all
*absolute* points. Traces here are geometric Frobenius on V_ℓ of
the special fiber.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
variable {U : Scheme.{0}}

def traceSum (A : AGp U) (k : Type) [Field k] : ℚ :=
  ∑ᶠ x : U.pt k, FFPoly.tr (A.baseChange x.hom)

def IsL (p : ℕ) [Fact p.Prime] (A : AGp U) (L : PolyFrac ℚ) : Prop :=
  ∀ n : ℕ, 0 < n → L.ghost n = traceSum A (GaloisField p n)

end OAI.AlgebraicGeometry.FunctionFieldBSD

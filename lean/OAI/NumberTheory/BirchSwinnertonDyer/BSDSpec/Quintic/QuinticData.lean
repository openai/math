module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.Three89
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic

/-!
# Data for the quintic example
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open Three89 IntermediateField

abbrev Five := ZMod 5

/-- Canonical height of (13,33) on F₁. -/
def h := Elliptic.canonicalHeight F1 R

/-- H = ℚ(ξ+ξ⁻¹), ξ = exp(2πi/11), and enumeration of Gal(H/ℚ)
in which 1 corresponds to squaring ξ. -/
structure FieldData (H : IntermediateField ℚ ℂ) where
  rot : Five ≃ Gal(H/ℚ)
  b : H
  gen : H = ℚ⟮(b : ℂ)⟯
  root : (b : ℂ) = let ξ := Complex.exp (2 * Real.pi * Complex.I / 11); ξ + ξ⁻¹
  step : rot 1 b = b^2 - 2
  add (i j) : rot (i+j) = rot i * rot j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

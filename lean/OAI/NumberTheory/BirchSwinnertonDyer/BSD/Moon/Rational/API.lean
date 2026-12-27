module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.Result

/-!
# Smooth-proper rationality

Integral moments together with weights rigidify the spectra.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational

open CategoryTheory AlgebraicGeometry
open BSDSpec.Moon BSDSpec.Trace

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}

theorem spectrum (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] (w : ℕ) :
    ∃ Λ, Spectrum f w Λ ∧ PureAt ⊥ (Nat.card k) w Λ := by
  exact spectrum_aux f w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational

module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Complex
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L

/-!
# Internal forms of Corollary 1.2

We derive these within the representation theory and class field theory
framework of OAI.NumberTheory.Transcendence, before transport to the external statements
in `LFunction.EulerFactors`. Here `HeckeNonvanishing` refers to the meromorphic continuation
specified by `Thesis.LTheory`, and `ArtinNonvanishing` to the one specified by
`Artin.ComplexTheory`; meromorphic functions are taken in normal form,
so the assertion excludes poles as well.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField

/-- No off-line strip divisor, for Hecke L-functions. -/
def HeckeNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : CFT.Hecke K)
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → χ.L S s ≠ 0

/-- No off-line strip divisor, for Artin L-functions. -/
def ArtinNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ρ : Artin qbar (GK K))
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → ρ.complexL S s ≠ 0

end OAI.NumberTheory.ExtendedRiemannHypothesis

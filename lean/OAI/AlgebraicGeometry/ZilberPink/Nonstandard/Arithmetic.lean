module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.NumericBounds
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Real
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Complex

/-!
# Arithmetic and world modality

`∀ᵂ` extends the syntax "eventually" to also assume an arithmetic
package. Thus we can use its structures, tactics for arithmetic, etc.,
by default in our worlds.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

/-- Essential arithmetic, with also a couple of key instances of saturation. -/
class Arith (M : World) : Prop extends
    BaseArith M, NumFacts M, TowerFacts M, RealAPI M, ComplexAPI M where
  satR {I : Type} [Countable I] (a b : I → ★ ℝ) :
    (∀ s : Finset I, ∃ x, ∀ i ∈ s, a i < x ∧ x < b i) →
      ∃ x, ∀ i, a i < x ∧ x < b i
  satUpperN {I : Type} [Countable I] (a : I → ★ ℕ) :
    (∀ s : Finset I, ∃ x, ∀ i ∈ s, a i < x) → ∃ x, ∀ i, a i < x

theorem Arith.event : ∀ᶠ M in World.good, Arith M := by
  eventually M =>
  have base := ‡BaseArith.event
  refine {
    toBaseArith := base
    toNumFacts := by apply ‡NumFacts.event
    toTowerFacts := ‡TowerFacts.event
    toRealAPI := ‡RealAPI.event
    toComplexAPI := ‡ComplexAPI.event
    satR := ?_
    satUpperN := ?_ }
  · intro I _ a b h
    saturate
    exact h
  · intro I _ a h
    saturate
    exact h

/--
Eventually in sufficiently good worlds.
Introduces `[M : World]` and `[Arith M]`.
-/
scoped macro "∀ᵂ " M:ident ", " p:term : term =>
  `(Filter.Eventually (fun [$M : World] => ∀ [Arith $M], $p) World.good)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

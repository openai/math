module

public import OAI.NumberTheory.Langlands.BT.AptAPI
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simultaneous measurements on a flat

If an affine flat lies in a scalar-bounded component of a BT geometry,
there is a random linear form on the domain of the flat which realizes
rank differences by integration. This remains true after forming
arbitrary finite lattice expressions in translates.

Uses the common centered-translations argument of
`OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Translations` (cf. Paper 2 `fc:localu:plate`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.BT

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace (StrongDual ℝ E)]
variable {X : Type v} [Lattice X] [Ranked X] [BT X]

/-- Representation by linear forms on a flat. -/
structure World (F : E → X) where
  μ : Measure (StrongDual ℝ E)
  finite : IsFiniteMeasure μ
  compact : ∃ K, IsCompact K ∧ ∀ᵐ ℓ ∂μ, ℓ ∈ K
  Rel : (StrongDual ℝ E → ℝ) → X → Prop
  linear (x : E) : Rel (· x) (F x)
  roll ⦃f a⦄ : Rel f a → ∀ s, Rel (fun ℓ => f ℓ + s) (shift a s)
  sup ⦃f g a b⦄ : Rel f a → Rel g b → Rel (f ⊔ g) (a ⊔ b)
  inf ⦃f g a b⦄ : Rel f a → Rel g b → Rel (f ⊓ g) (a ⊓ b)
  continuous ⦃f a⦄ : Rel f a → Continuous f
  rk_eq ⦃f a⦄ : Rel f a → rk a = rk (F 0) + ∫ ℓ, f ℓ ∂μ

class WorldAPI : Prop where
  flat_world
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {X : Type v} [Lattice X] [Ranked X] [BT X]
    [MetricSpace X] [BTMetric X] [Flat X]
    (F : E → X)
    (aff : ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      F ((1-t) • x + t • y) = interp (F x) (F y) t)
    (bd : ∀ x, IsScalarBound (F 0) (F x)) :
    Nonempty (World F)

export WorldAPI (flat_world)

end OAI.NumberTheory.Langlands.BT

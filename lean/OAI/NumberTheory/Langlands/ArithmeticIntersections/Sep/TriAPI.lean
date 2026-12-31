module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor Filter MeasureTheory
open scoped Topology

variable {F : Type} [Field F]

/-- Raw volume from a price. -/
def Raw.ofPrice (p : Price ℂ F) : Raw F := ⟨fun X => X.vol p⟩

/-- Average sheetwise raw volume. -/
def Raw.mean (μ : ProbabilityMeasure (Price ℂ F)) : Raw F :=
  ⟨fun X => ∫ p : Price ℂ F, X.vol p ∂μ⟩

structure VolLaw (p : Price ℂ F) (τ : Tariff F) : Prop where
  law : (Raw.ofPrice p).Law τ
  score :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ J, p.score (Tri.fmt J) X.entries X.scores = ↑(X.priced p J)
  tendsto :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    Tendsto (X.centered p) atTop (𝓝 (X.vol p))
  priced_pow :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ J I [Fintype I] [DecidableEq I],
      (X.pow I).priced p J = Fintype.card I * X.priced p J

/-- Mean volume law and passage from averages (no joint measurability in J). -/
structure MeanVolLaw (μ : ProbabilityMeasure (Price ℂ F)) (τ : Tariff F) : Prop where
  law : (Raw.mean μ).Law τ
  integrable_priced :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ J, Integrable (fun p => X.priced p J) μ
  tendsto :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    Tendsto (fun J => ∫ p : Price ℂ F, X.centered p J ∂μ)
      atTop (𝓝 ((Raw.mean μ).val X))

class VolAPI : Prop where
  price :
    ∀ {F} [Field F] {p : Price ℂ F} {τ : Tariff F},
      p.MetricLaw τ → τ.side = 0 → VolLaw p τ
  mean :
    ∀ {F} [Field F] {μ : ProbabilityMeasure (Price ℂ F)} {τ : Tariff F},
      (∀ᵐ p : Price ℂ F ∂μ.toMeasure, p.MetricLaw τ) → τ.side = 0 → MeanVolLaw μ τ
  triangle :
    ∀ {F} [Field F] {u : Raw F}, u.Law .trivial →
    ∀ {R B C D E} [Fintype R] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
      {X : Tri F R B C} {Y : Tri F R B D} {Z : Tri F R B E},
      X.Sound → Y.Sound → Z.Sound →
      u.val (X.cat Z) + u.val Y ≤ u.val (X.cat Y) + u.val (Y.cat Z) + 4

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

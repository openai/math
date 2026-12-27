module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.Neb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.TangentProof

/-! Tangent path estimate for grid propagation. -/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
open CAT RS _root_.Filter Filter Topology Set
open scoped NNReal

universe u

variable {R Γ : Type} [MetricSpace R] [Surface R] [Group Γ] [MulAction Γ R]
    [ConnectedSpace R] [SecondCountableTopology R] [Countable Γ]
    [MeasurableSpace R] [BorelSpace R]

/-- Tangent pseudo-distance controlled by arena energy. For an invariant-distance
field with regular finite periods. Need a projection to `Sky` whose composite into
the stabilized W-space contracts (including for holes); projection of the field
has letter monodromy. Constants independent of world, field, monodromy and anchor. -/
theorem tangent_path [GoodMetric R] (a : Arena R Γ) (x y : R) :
    ∃ C > (0:ℝ),
    ∀ {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
      {f : R → X}, a.Reg f →
    ∀ {k : ℝ≥0}, LipschitzWith k f →
      (∀ (g : Γ) z w, dist (f (g • z)) (f (g • w)) = dist (f z) (f w)) →
    ∀ {S : World} {A : Type} [Finite A] [Nonempty A]
      {P : X → S.Sky A}, W.Contracts (neb ∘ P) →
      (∀ g : Γ, ∃ e : A ≃ A, ∀ z, P (f (g • z)) = e ◂ₛ P (f z)) →
    ∀ (t : ℝ) {L : ℝ}, 0 ≤ L →
      td t (P (f x)) (P (f y)) ^ 2 ≤
        C * (1 + L) * (a.J f + Real.exp (-L) * (k:ℝ)^2) := by
  exact tangent_path_aux a x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalDetector
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Detector
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Standard

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Admissibility of plots representing derivations
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FlagRealization

omit [Tangent.Current] in
lemma accepted : ∀ᵂ M, ∀ {S X s v g}, TangentStage S X s v g →
    ∀ {d : ★ℕ}, Standard d → ∀ a : ★X.X.H.A, ☆(a ∈ coordinateStage X.X d) → Accepted s g a := by
  eventually M =>
  intro S X s v g c d hd a ha
  obtain ⟨z,e,t⟩ := c.listen.2 hd a ha
  refine ⟨z,e.symm,fun D => Eq.trans ?_ (t D).symm⟩
  transfer; rfl

omit [Tangent.Current] in
lemma through : ∀ᵂ M, ∀ {S X s v g}, TangentStage S X s v g → Through s g := by
  eventually M =>
  intro S X s v g c D
  refine ⟨c.listen.1 D,fun a => ?_⟩
  obtain ⟨z,e,t⟩ := ‡accepted c standard_zero ✧(X.X.coord a)
    (by transfer; unfold coordinateStage; rw [stage]; exact ⟨_,rfl⟩)
  refine ⟨z,Eq.trans ?_ e,Eq.trans ?_ (t D)⟩
  · transfer; rfl
  · transfer; rfl

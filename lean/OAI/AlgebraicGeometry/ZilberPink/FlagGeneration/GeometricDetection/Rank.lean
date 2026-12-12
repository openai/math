module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalDetector
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Standard

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Rank and filtration indices
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open scoped Classical in
abbrev axes [M : World] {n : Ix} (Y : EstimateFamily n) : Ix := ☆(FI.of Y.ι)

abbrev Ax [M : World] {n : Ix} (Y : EstimateFamily n) := (axes Y).E

namespace InternalDetector

lemma rank : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    Finite n.E ∧ Finite (Ax Y) := by
  eventually M =>
  rintro X n Y w m d s ⟨k,hk,h⟩
  have := ‡indexWorld
  refine ⟨(n.finite_iff).mpr ((standard_natCast d).of_le ?_),
    ((axes Y).finite_iff).mpr (hk.of_le ?_)⟩
  · transfer [h]
    let := w.dec
    exact h.boundedDetector.rank
  · transfer [h]
    exact h.card

lemma labels : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∃ e : n.E → ℤ, (fun r => (e r : ★ℤ)) = asVec ℤ n.E ✧Y.e := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩
  have atEach (r : n.E) : ∃ z : ℤ, (z : ★ℤ) = asVec ℤ n.E ✧Y.e r := by
    apply ‡GrowthBounds.standard_int (standard_natCast d)
    unfold asVec
    transfer [h]
    exact h.boundedGauge.grade _
  choose e he using atEach
  exact ⟨e,funext he⟩

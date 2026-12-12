module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FamilyDescent

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Expansion of frame entries of bounded program depth
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

omit [Tangent.Current] in
lemma idIx [M : World] {n : Ix} (x : n.E) : toIx _ x = x := rfl

lemma expand_frame : ∀ᵂ M, CostCriterion → ∀ [AutWorld M] {n : Ix} {Y : EstimateFamily n} [Finite (Ax Y)]
    {S : Scale} [IsAlgClosed S.K] {y} (ι : CenterCoordinates S Y y), S.Over ☆Y.E →
    ∀ {d : ★ℕ}, Standard d → ☆(FrameDepth Y d) →
      ι.arcCoordinates.MatrixExpansion Y.frame (frameGradient Y) ∧
        ∀ i, ι.arcCoordinates.MatrixExpansion (formAt Y i) (formGradient Y i) := by
  eventually M =>
  intro cr _ n Y _ S _ y ι overS d hd h
  have w := ‡walk cr (‡expansion_induction ι overS) hd
  constructor
  · intro r c
    have h' := w ✧(sheet Y.g r c) (by transfer [h]; exact h.g ..)
    unfold CenterCoordinates.Expands at h'
    apply h'.follows
    · intro z
      simp only [Availability.EstimateFamily.frame, asMat, Matrix.of_apply, idIx]
      transfer
      rfl
    · intro j z
      simp only [frameGradient, asMat, Matrix.of_apply, idIx]
      transfer
      rfl
  · intro i r c
    have h' := w ✧(form Y.V i r c) (by transfer [h]; exact h.ω ..)
    unfold CenterCoordinates.Expands at h'
    apply h'.follows
    · intro z
      simp only [formAt, asMat, Matrix.of_apply, idIx]
      transfer
      rfl
    · intro j z
      simp only [formGradient, asMat, Matrix.of_apply, idIx]
      transfer
      rfl

module

public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.Movie.Projected

/-!
# SW energy contradiction, interface

A movie of either SW type (zero or positive geometric weight)
cannot admit a split projection on a theater at word rate one.

This states the lemma to be proved.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

def NoProjection : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n : ℕ} [NeZero n] {B : Movie K n 1} {S : Roll K} {R : Theater B.C S},
    B.SW → B.Projected S R 1 → (∀ k, (R k).SplitOK) → False

end OAI.NumberTheory.Langlands.BlochKato.SW

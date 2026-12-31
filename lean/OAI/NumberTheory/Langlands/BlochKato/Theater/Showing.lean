module

public import OAI.NumberTheory.Langlands.BlochKato.Movie.Produced
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.Movie.Projected
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Dew

/-!
# Projection capability

Input is an arithmetic movie with certified encoders. Output is an engine
at each width on the surface read off from that movie, with calibration,
hydration, etc. Does **not** require a local reciprocity price bound (cf.
P8 Spotlight). Used by both the same-weight and the soft-rank arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K]

def Showing (O : Origins K) (S : Roll K) : Prop :=
  ∀ {n m} {B : Movie K n m}, B.Sound → B.Produced O →
    ∀ r : ℝ, 0 < r → ∃ R, B.Projected S R r ∧ R.Dew ∧ ∀ k, (R k).SplitOK

end OAI.NumberTheory.Langlands.BlochKato.Theater

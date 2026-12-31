module

public import OAI.NumberTheory.Langlands.BlochKato.Movie
public import OAI.NumberTheory.Langlands.Origins
public import OAI.NumberTheory.Langlands.Reel.Encoder.Certified

/-! # Arithmetic certificates for movies -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Movie

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K]
  [GalCompact K] [Stabilizers K] {n m : ℕ}

/-- Underlying reel realized by the given origins, and every encoder certified. -/
structure Produced (B : Movie K n m) (O : Origins K) : Prop where
  realizes : B.C.Realizes O
  certified (N : ℕ) : (B.enc N).Certified

end OAI.NumberTheory.Langlands.BlochKato.Movie

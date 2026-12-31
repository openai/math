module

public import OAI.NumberTheory.Langlands.BlochKato.Projector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Validity of projectors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Projector

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Base} (P : Projector C k B)

/-- RF tape hypotheses. -/
structure Valid : Prop where
  phase : P.label.Phase P.motion
  full : P.t.Full
  uses : P.t.uses = Set.univ
  retained : C.good ⊆ P.motion.retained
  exists_phi {p} : p ∈ C.good → ∃ ω, P.motion.h p ω = C.phi k p
  conjugate {p} : p ∈ C.good → ∀ ω, IsConj (P.motion.h p ω) (C.phi k p)

end OAI.NumberTheory.Langlands.BlochKato.Projector

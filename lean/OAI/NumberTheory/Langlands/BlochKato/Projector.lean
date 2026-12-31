module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

/-!
# The tape at one stage

The RF material (in the vocabulary of P9): tape and
motion with compact labels. Here just data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- RF material, over the primal base. -/
structure Projector (C : Reel K) (k : ℕ) (B : Base) where
  L : ℝ
  t : Tape B.P L
  label : t.Label (C.G k)
  motion : PrimeMotion B.P (C.G k)

variable {C : Reel K} {k : ℕ} {B : Base} (P : Projector C k B) {R : Arith}
  (r : Arith.Reversal B.R R)

/-- The tape bundle in emitter orientation. -/
@[instance_reducible]
def Projector.rfBundle (w : ℝ) : R.Bundle :=
  r.bundle (P.t.T w)

/-- The raw RF slot in emitter orientation. -/
def Projector.rfSlot (w : ℝ) (f : Profile (C.G k)) : (P.rfBundle r w).Cut :=
  r.cut (P.label.kernel w f)

end OAI.NumberTheory.Langlands.BlochKato

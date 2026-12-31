module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs

/-!
# Moving exposure bands

For toric lag pulses (pulse:times in pulses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-- Exposures with a moving upper endpoint. Each endpoint moves with a block in `J`, or
stays fixed. -/
structure Bands (ι κ J : Type) extends Sheet ι κ where
  block : κ → Option J

namespace Bands

variable {ι κ J : Type} (B : Bands ι κ J)

def sheet (t : J → ℝ) : Sheet ι κ :=
  { B.toSheet with hi := fun a => B.hi a + ((B.block a).map t).getD 0 }

def Forward (t : J → ℝ) : Prop :=
  ∀ a, B.lo a ≤ (B.sheet t).hi a

variable [Fintype κ]

open Classical in
def mult (j : J) (i : ι) : ℕ :=
  ∑ a, if B.color a = i ∧ B.block a = some j then 1 else 0

/-- Positivity requirement; forces contraction at infinity. -/
structure Good : Prop where
  static (a : κ) : B.block a = none → B.lo a ≤ B.hi a
  pos (j : J) (i : ι) : 0 < B.mult j i

end Bands
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

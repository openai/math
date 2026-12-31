module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

import all OAI.NumberTheory.Langlands.Valid
import all OAI.NumberTheory.Langlands.Base.Impl

/-!
# Projection of a valid base to EC

Also gives typeclass instances of Full, Trimmed, Coherent, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

variable (B : Base)

theorem exists_ec [B.Valid] : ∃ Λ, B.R.EC Λ := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  exact h.2.1

instance [B.Valid] : B.R.Full := B.exists_ec.choose_spec.full

instance [B.Valid] : B.R.Trimmed := B.exists_ec.choose_spec.trimmed

end OAI.NumberTheory.Langlands.Base

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Results


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common P4

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Strong BSD via geometric isogeny comparison. -/
theorem strong_via_rel (A : AV K) : HasLead A.euler.L A.rank A.B := by
  let i : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have h := leading_rel Basin.chosen A i.toRingHom
  rw [Basin.δ_bc, Basin.degree_zero, Real.exp_zero, mul_one] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

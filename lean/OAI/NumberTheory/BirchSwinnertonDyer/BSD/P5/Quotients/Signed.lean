module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
# Signed relative quotient formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients

open Common CategoryTheory
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ

open P4

variable (B : Basin) {K M : Type} [Field K] [NumberField K] [Places K]
  [Field M] [NumberField M] [Places M]

theorem leading (A : AV K) : HasLead A.euler.L A.rank (expected B A) := by
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  rw [expected, correction_eq B A i]
  exact P7.leading_rel B A i

/-- Strong BSD propagates through geometric isogenies, including conjugates. -/
theorem leading_conjugate (A : AV K) (X : AV M) (i : K →+* Ω) (j : M →+* Ω)
    (h : Conjugate (A.bc i) (X.bc j)) :
    HasLead A.euler.L A.rank A.B ↔ HasLead X.euler.L X.rank X.B := by
  obtain ⟨σ,h⟩ := h
  exact P7.leading_geo_iff A X (σ.toRingHom.comp i) j h

theorem leading_covered {A : AV K} (h : Covered A) :
    HasLead A.euler.L A.rank A.B := by
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  exact (P7.leading_iff Basin.chosen A i).mpr (covered_δ _ h i)

theorem leading_quotient {ι : Type*} [Fintype ι] (t : ι → Item) (h : Balanced B t) :
    HasLead (quotient t) (ord t) (predicted t) := by
  rw [← predict B t h]
  push_cast
  exact HasLead.prod Finset.univ fun i _ => (leading B (t i).A).zpow (t i).n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients

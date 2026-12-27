module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.RelativeBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.SignChoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common P4

local notation "Ω" => AlgebraicClosure ℚ

variable {K L : Type} [Field K] [NumberField K] [Places K]
  [Field L] [NumberField L] [Places L]

/-- Relative leading coefficient theorem. -/
theorem leading_rel (B : Basin) (A : AV K) (i : K →+* Ω) :
    HasLead A.euler.L A.rank ((A.B * Real.exp (Module.finrank ℚ K * B.δ (A.bc i)) : ℝ) : ℂ) := by
  rw [B.δ_bc]
  exact P5.positive_relative B A (av_zeroFree A)

/-- Thus correctness of the strong BSD formula propagates by geometric
isogeny, and we can combine different geometric isogeny classes too. -/
theorem leading_iff (B : Basin) (A : AV K) (i : K →+* Ω) :
    HasLead A.euler.L A.rank A.B ↔ B.δ (A.bc i) = 0 := by
  have h := leading_rel B A i
  constructor
  · intro k
    have hr := Complex.ofReal_injective (h.unique k).2
    have hf : 0 < (Module.finrank ℚ K : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    have hz : Real.exp _ = Real.exp 0 :=
      mul_left_cancel₀ A.B_ne_zero (hr.trans (by simp))
    exact (mul_eq_zero.mp (Real.exp_injective hz)).resolve_left hf.ne'
  · intro e
    simpa [e] using h

lemma leading_geo_iff (A : AV K) (X : AV L) (i : K →+* Ω) (j : L →+* Ω)
    (h : (A.bc i).toGS.Isogenous (X.bc j).toGS) :
    HasLead A.euler.L A.rank A.B ↔ HasLead X.euler.L X.rank X.B := by
  rw [leading_iff Basin.chosen A i, leading_iff Basin.chosen X j,
    Basin.chosen.δ_eq_of_isogenous h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

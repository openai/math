module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.SignChoice


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem strong_bsd (A : AV K) : HasLead A.euler.L A.rank A.B :=
  P5.positive A (av_zeroFree A)

theorem leading_coefficient (A : AV K) :
    Finite A.Sha ∧ 0 < A.B ∧
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re ∨ s = 1} ∧
      (∀ s : ℂ, 3/2 < s.re → f s = A.L s) ∧
      (∀ s : ℂ, 1 < s.re → f s ≠ 0) ∧
      analyticOrderAt f 1 = A.rank ∧
      iteratedDeriv A.rank f 1 / A.rank.factorial = A.B :=
  ⟨inferInstance, A.B_pos, (strong_bsd A).unshift⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Endgame.Discrepancy

/-!
# Interface to the relative theorem, before Lie descent
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Common P4

theorem exists_global_relative {K : Type} [Field K] [NumberField K] [Places K]
    (B : Basin) (A : AV K) :
    ∃ P, Behavior.Global P A.euler.L (1/2) A.rank (A.B * Real.exp (B.degree (A.res ℚ).toGS)) := by
  exact Endgame.exists_global_relative B A

/-- Zero-free case, in terms of the degree on the Weil restriction. -/
theorem positive_relative {K : Type} [Field K] [NumberField K] [Places K]
    (B : Basin) (A : AV K) (h : ZeroFree A.euler.L) :
    HasLead A.euler.L A.rank ((A.B * Real.exp (B.degree (A.res ℚ).toGS) : ℝ) : ℂ) := by
  exact Endgame.positive_relative B A h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

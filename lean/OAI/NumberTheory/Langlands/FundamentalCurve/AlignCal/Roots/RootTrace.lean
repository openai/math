module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Pivot


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


open Pivot Var

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
  {M : ModeAlg} {S : Stage M N C} {σ : Type} [Finite σ] {X : σ → C} {w : Ctx Noise}

/-- Fully centered A trace (unnormalized). -/
def Roots.trace (r : Roots S w X) (U : Sb (bipro X)) :=
  traceBill M w (r.g U) ((len C).sb U)

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

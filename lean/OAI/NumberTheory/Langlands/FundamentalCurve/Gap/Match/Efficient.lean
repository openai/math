module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Sample
public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.BiproductWidth

/-!
# Efficiency of a matching
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

variable {I S : Type*} [Fintype I] [DecidableEq I] [Finite S]
    {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C}

/-- Bounded-score input to the gap argument. -/
structure Match.Efficient (M : Match I S) (F : Score (Sb (bipro X))) (n : ℕ) (K : ℝ) :
    Prop where
  active : M.A.Nonempty
  pos : 0 < n
  finite : F.FiniteStep
  range : F.InRange (-1) 1
  bit : Recording.bitCost F M.p ≤ K / √n
  test : 1 / K ≤ 𝔼 ω : Sample I n, F.width (M.dot ω)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap

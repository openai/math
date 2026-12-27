module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ
open P2 Log BSD.Bound SharedCat

/-- Unary seed certificate delivery condition (for any partial catalog on which the
blocks are allowed, with appropriate validity hypotheses). Non-exposed to keep the
`Offers` definition lightweight and early. See `Germ.Accessor`. -/
public def Delivered :
    (R : Realization) → [R.World] →
    {α : Type} → (b : Budget α) → (α → AxBlock ℝ Unit) →
    (w : α → Wrd Unit) → ((i : α) → Matrix (w i).ι (w i).ι ℤ) →
    Ctrl b.u ℝ → Cut (Ctrl b.u ℝ) → Cut (Ctrl b.u ℝ) → Cut (Ctrl b.u ℝ) → Prop := by
  exact Issue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ

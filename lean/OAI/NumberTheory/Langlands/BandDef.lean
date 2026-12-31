module

public import OAI.NumberTheory.Langlands.Price.TangentDef
public import Mathlib.Data.Multiset.AddSub
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# Integrated charge of high pieces
-/

public section

namespace OAI.NumberTheory.Langlands
open CategoryTheory Limits

/-- A finite filtration with specified (unordered) grades. -/
inductive TriCat.Layers (C : TriCat) : C → Multiset C → Prop
  | nil {X} (h : IsZero X) : C.Layers X 0
  | step {A X B m} (t : C.ext A X B) (g : C.Layers A m) :
      C.Layers X (B ::ₘ m)

namespace Price

variable {C : TriCat} (P : Price C)
  {E : Type*} [NormedAddCommGroup E]

structure Capped (W : C → E) (K : ℝ) : Prop where
  charge : IsCharge W
  nn : 0 ≤ K
  bound (X : C) : ‖W X‖ ≤ K * P.mass X

/-- Integral from a to b of W on the high cuts of X. -/
noncomputable def bandHigh [NormedSpace ℝ E] (W : C → E) (a b : ℝ) (X : C) : E :=
  ∫ t in a..b, W (P.upper t X)

end Price
end OAI.NumberTheory.Langlands

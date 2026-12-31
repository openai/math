module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Total
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound

/-!
# Degree and neutrality in finite averages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith} {ι : Type} (X : ι → R.Bundle)

namespace Fold

theorem neutral (h : ∀ i, (X i).Neutral) (t : Fold ι) : (t.bundle X).Neutral := by
  induction t with
  | leaf i => exact h i
  | pair _ _ hs ht => exact hs.bip ht

theorem le_d (c) (f : ι → ℝ) (h : ∀ i, (f i : EReal) ≤ (X i).d (c i)) (t : Fold ι) :
    (t.total f : EReal) ≤ (t.bundle X).d (t.cut X c) := by
  induction t with
  | leaf i => rw [total_leaf]; exact h i
  | pair _ _ hs ht => rw [total_pair]; exact Bundle.le_d_prod hs ht

end Fold

namespace Avg.Valid

variable {a : Avg R ι}

theorem neutral_bundle [NeutralTensor R] (ha : a.Valid) (h : ∀ i, (X i).Neutral) :
    (a.bundle X).Neutral :=
  Fold.neutral _ (fun i => ha.neutral.tensor (h i)) _

theorem le_d (ha : a.Valid) (c) (f : ι → ℝ)
    (h : ∀ i, (f i : EReal) ≤ (X i).d (c i)) :
    (avgReal f : EReal) ≤ (a.bundle X).d (a.cut X c) := by
  rw [← ha.total]
  exact Fold.le_d _ _ _ (fun i => Bundle.le_d_tLeft ha.neutral (h i)) _

end Avg.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

module

public import OAI.NumberTheory.Langlands.AR.TraceRow
public import OAI.NumberTheory.Langlands.AR.Quotients

/-!
# Target: ultralimits of passive towers with neutral quotients

Abstract version not specifying the resulting categories but requiring
neutral quotients. Plan: concrete ultralimit (`AR.UltraAPI`) followed by
extension to intervals with neutral endpoints.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AR

class UltraQuotAPI : Prop where
  exists_ladder {I J Ω : Type} {n : I → ℝ}
    (U : UFrame J) [U.CI] (k : J → ℝ) (hk : ∀ i, 0 < k i)
    (Z : J → Ladder n Ω) (L : Panel.Law Ω) (h : ∀ i, (Z i).Nonpos L) :
    ∃ W : Ladder n Ω, W.Good L ∧ (W.R 0).HasQuotients ∧
      ∀ X, Admissible U k (fun i => (Z i).R 0) X →
        ∃ Y, Nonempty (TraceLadder U k Z X W Y)

end OAI.NumberTheory.Langlands.AR

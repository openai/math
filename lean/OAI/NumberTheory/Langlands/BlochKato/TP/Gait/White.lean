module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamBasic

/-!
# All-color interval tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio

/-- Positive, supported exactly throughout an open interval of span < η,
constant in color. Support here means non-zero set (not closed support). -/
def White {K : Type} [Group K] [TopologicalSpace K] (η : ℝ) (e : Seam K) : Prop :=
  ∃ lo hi : ℝ, lo < hi ∧ hi - lo < η ∧ 0 ≤ e ∧
    (∀ z, e z ≠ 0 ↔ z.1.toAdd ∈ Set.Ioo lo hi) ∧
    ∀ t g, e (t,g) = e (t,1)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

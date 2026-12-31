module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets

/-!
# Extra-fast template
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

/-- Availability of positive symmetric null templates at the trivial color level,
with arbitrarily fast exponential decay. -/
def Fast (P : Packets G) : Prop :=
  ∀ B : ℝ, 4 ≤ B →
    ∃ f ∈ P.null, 0 < f ∧ f.Level (coarse G) ∧ f.flip = f ∧
      ∀ j, ∃ C, Across (cone B) j f.bal C

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

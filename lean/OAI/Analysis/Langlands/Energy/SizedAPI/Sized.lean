module

public import OAI.Analysis.Langlands.Energy.MeshLaw

/-!
# Stronger geometry for balanced tree cost estimates
-/

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

/-- Sized grid available for unit horizon. -/
public class SizedAPI : Prop where
  grid (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b →
      ∃ g : GapGrid G C b 1, (g.n : ℝ) ≤ Real.exp (C * b)

end OAI.Analysis.Langlands.Energy

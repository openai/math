module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.RankedLimit

/-! Topology of a form component. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

variable {R : Arith} {P : R.G}

namespace Component

variable (L : Form P)

theorem range_val : Set.range (val (L := L)) = Metric.eball L ⊤ := by
  ext M
  exact ⟨by rintro ⟨X, rfl⟩; exact X.finite, fun h => ⟨⟨_, h⟩, rfl⟩⟩

theorem isometry_val : Isometry (val (L := L)) := fun _ _ => rfl

theorem isClosed_range_val : IsClosed (Set.range (val (L := L))) := by
  rw [range_val]
  exact Metric.isClosed_eball_top

instance [FormComplete R] : CompleteSpace L.Component :=
  (isometry_val L).isUniformInducing.completeSpace (isClosed_range_val L).isComplete

instance [FormComplete R] : RankCC L.Component :=
  RankMetric.rankCC_of_completeSpace _

end Component

theorem lipschitz_deg : LipschitzWith 1 (@deg R P) := by
  intro L M
  rcases lt_or_eq_of_le (le_top (a := edist L M)) with h | h
  · exact lipschitz_rk (α := M.Component) ⟨L, h⟩ M.base
  · simp [h]

theorem continuous_deg : Continuous (@deg R P) := lipschitz_deg.continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Move
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Convexity in site placement with views

Convenience API in terms of `Price.cost`, and the subadditive form
for cold prices.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}

namespace Price

theorem convexOn_cost (p : PlanePrice v) (V : View S X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V.map f) T).unbotD 0) := by
  simp only [cost_map]
  exact p.convexOn_real ..

theorem cost_translation (p : PlanePrice v) (V : View Plane X) (T : X → K) (z : Plane) :
    p.cost (V.map (· + z)) T = p.cost V T := by
  rw [cost_map, p.val_translation]
  rfl

/-- Convexity stated in `WithBot` form (if any terms are bot, all are). -/
theorem cost_convex (p : PlanePrice v) (V : View S X) (T : X → K)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.cost (V.map (a • f + b • g)) T ≤
      scaleBot a (p.cost (V.map f) T) + scaleBot b (p.cost (V.map g) T) := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h]
  simp only [p.val_eq_real _ h, scaleBot_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (p.convexOn_real ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end Price

theorem ColdPrice.cost_map_add_le (p : ColdPrice K) (V : View S X) (T : X → K)
    (f g : S → Plane) :
    p.cost (V.map (f + g)) T ≤ p.cost (V.map f) T + p.cost (V.map g) T := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← scaleBot_le_scaleBot h, ← p.cost_hom _ T h, scaleBot_add, View.map_map]
  simpa only [← smul_add] using! p.cost_convex V T f g h.le h.le (by norm_num)

end OAI.NumberTheory.ExtendedRiemannHypothesis

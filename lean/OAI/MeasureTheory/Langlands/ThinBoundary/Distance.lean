module

public import OAI.MeasureTheory.Langlands.ThinBoundaries

/-!
# Boundary condition with a distance

The controlled-boundary condition in terms of **any** distance with a uniform
Lipschitz upper bound for exponential rays suffices (uniformly in the cell).
-/

public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- From metric tube bounds to our boundary condition.

Intended application `d` any smooth-metric distance, but no metric axioms required. -/
theorem ThinBoundary.of_distance (d : G → G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ g X, d g (g * LieAlg.exp X) ≤ c * ‖X‖)
    {B γ : ℝ} (hγ : 0 < γ) {s : Set G} (hs : MeasurableSet s)
    (htube : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (haarProb G).real {g | ∃ y ∈ frontier s, d g y < ε} ≤ B * ε ^ γ) :
    ThinBoundary s (max B 1 * (c + 1) ^ γ) γ := by
  have h1 : 1 ≤ c + 1 := by linarith
  refine ⟨hs, one_le_mul_of_one_le_of_one_le (le_max_right ..)
    (Real.one_le_rpow h1 hγ.le), hγ, ?_⟩
  intro r hr
  rw [mul_assoc, ← Real.mul_rpow (by positivity) hr.le]
  by_cases he : (c + 1) * r ≤ 1
  · refine (measureReal_mono ?_).trans ((htube _ (by positivity) he).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    rintro g ⟨X,hX,hg⟩
    exact ⟨_,hg, (hd ..).trans_lt ((mul_le_mul_of_nonneg_left hX hc).trans_lt (by linarith))⟩
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_right ..)
      (Real.one_le_rpow (le_of_not_ge he) hγ.le))

end OAI.MeasureTheory.Langlands

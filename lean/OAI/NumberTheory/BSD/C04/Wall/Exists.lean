module

public import OAI.NumberTheory.BSD.C04.WallExp
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C04.ColRat

public section
noncomputable section

namespace OAI.NumberTheory.BSD.WallPos

variable {ι : Type*} [Finite ι]

private theorem weight_outer (v : ι → ℚ) (d : ℚ) (hd : 0 ≤ d) :
    ∃ x : WallPos ι ℚ, weight x = d • Herm.outer v := by
  by_cases hv : v = 0
  · exact ⟨0, by rw [map_zero, hv, Herm.outer_zero, smul_zero]⟩
  obtain ⟨c, hc⟩ := Col.exists_col v hv
  refine ⟨single (c.wall 0) ⟨d * Col.content v ^ 2, mul_nonneg hd (sq_nonneg _)⟩, ?_⟩
  rw [weight_single, Wall.sq_wall, Col.sq_eq]
  change (d * _) • _ = _
  rw [mul_smul, ← Herm.outer_smul, hc]

theorem exists_weight {A : Herm ι ℚ} (h : 0 ≤ A) :
    ∃ x : WallPos ι ℚ, weight x = A := by
  let := Fintype.ofFinite ι
  obtain ⟨d,v,hd,rfl⟩ := Herm.exists_eq_sum_outer h
  choose x hx using fun i => weight_outer (v i) (d i) (hd i)
  exact ⟨∑ i, x i, by rw [map_sum]; simp_rw [hx]⟩

end OAI.NumberTheory.BSD.WallPos

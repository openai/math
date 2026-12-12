module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.GraphDisk
import OAI.NumberTheory.Transcendence.Shared.TensorAnalysis

/-!
# Growth bounds
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence Groups Real Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {i : FI}
variable {X : AffineSystem i} {pr : i → ι} {j : X.patch}
variable {d : ℝ}

theorem period_bound (good : X.Good) (hd : 0 ≤ d)
    {y : ι → ℂ} (hy : y ∘ pr ∈ X.U j) (h : ‖y‖ ≤ exp d) :
    max ‖(X.P j (y ∘ pr)).val‖ ‖(X.P j (y ∘ pr))⁻¹.val‖ ≤ exp (X.bud * (d+2)) := by
  rw [exp_nat_mul]
  refine (good.growth j _ hy).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have a : ‖y ∘ pr‖ ≤ exp d := (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    (fun k => (norm_le_pi_norm y (pr k)).trans h)
  rw [exp_add]
  nlinarith only [a,one_le_exp hd,add_one_le_exp 2]

theorem Root.Sheet.graphLift_bound {r : Root ι} {x : ι → ℂ} {g}
    (good : X.Good) (hd : 0 ≤ d) (h : r.Sheet x d g)
    (maps : Set.MapsTo g (r.globe x d) (area X pr j r x)) (v : X.n → ℂ) :
    (r.graphLift X pr j v x d g).Bound
      (d + (Fintype.card X.n + X.bud * (d+2) + ‖v‖)) := by
  refine ⟨exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity))),
    fun {t} ht => ?_⟩
  have ht' : t + r.param x ∈ _ := Root.shift_mem ht
  let y := g (t + r.param x)
  rw [pi_norm_le_iff_of_nonneg (exp_pos _).le]
  rintro (a|b)
  · exact ((norm_le_pi_norm y a).trans (h.norm ht')).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  · let P := (X.P j (y ∘ pr))⁻¹.val
    refine ((norm_le_pi_norm (P *ᵥ v) b).trans (norm_mulVec_le_card P v)).trans
      (le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_left hd)))
    rw [exp_add, exp_add]
    exact mul_le_mul (mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
      ((le_max_right ..).trans (period_bound good hd (area_sector (maps ht')) (h.norm ht')))
      (norm_nonneg _) (exp_pos _).le)
      (by linarith [add_one_le_exp ‖v‖]) (norm_nonneg _) (by positivity)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Effects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Window

/-!
# Twin comparison bonuses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {A : Body X wt} {B : Body Y wt} (T : Twin A B)

variable {f g : Score X} {α Δ l r err : ℝ} {v : V}

omit [CompleteSpace Y] in
private theorem spec_zoom (hΔ : 0 < Δ) (ha : 0 < α) (v : V) (f : Score X) :
    B.spec v (((T.G f).scale Δ⁻¹).scale (α * Δ)) =
      B.R v (T.lift (scale α (A.point f))) := by
  rw [G, ← B.score_scale, ← B.score_scale,B.spec_score,T.lift_scale]

  rw [scale_scale (by positivity) (by positivity), mul_inv_cancel_right₀ hΔ.ne']

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Similar.symm (hs : A.Similar f g v α err) :
    A.Similar g f v α err := by
  unfold Body.Similar
  rwa [dist_comm]

/-- Lower bound on the local bonus at a place of comparison.
Combine over places by `B.excess_of`. -/
theorem bonus_similar (hΔ : 0 < Δ) (ha : 0 < α) (hl : l ≤ r)
    (hs : A.Similar f g v α err) (x y) :
    α * Δ * ((∫ t in l..r, size (((T.G g).scale Δ⁻¹).level t ⊓ y)) -
      (r-l) * (size (x ⊓ y) + dirDist (((T.G f).scale Δ⁻¹).level l) x)) -
      α * err * Real.sqrt (size (⊤ : X)) ≤
      B.bonus v (α * Δ * (r-l)) x y := by
  apply le_trans _ (B.bonus_window v (mul_pos ha hΔ) hl
    ((T.G_l2 f).scale Δ⁻¹) ((T.G_l2 g).scale Δ⁻¹) x y)
  refine sub_le_sub le_rfl ((gap_le_dist ..).trans ?_)
  rw [T.spec_zoom hΔ ha,T.spec_zoom hΔ ha,T.loc,
    B.mass_L,T.size_target,Real.sqrt_one,one_mul]
  exact hs.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin

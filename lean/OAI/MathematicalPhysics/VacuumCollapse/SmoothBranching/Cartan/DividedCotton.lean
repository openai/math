module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Cotton contraction

Recover the remaining slot of the Cartan curvature in vacuum from the
divided field, through points of the physical region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

public section
open SmoothBranching.Extensions
open scoped TensorLinear

open _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

lemma divided_cotton_at {A : Conn} {x : V 4} (ha : Regular A 1 x)
    (hk : K A x = 0) {u : ℝ} (ne : u ≠ 0)
    {d : T4 4} (hw : wCurv A x = u • d)
    {t : ℝ} {N : V 4}
    (hf : ∀ i j, F A x i j *ᵥ (u • Y (A x) + t • X + evalOne (e (A x)) N) = 0)
    (i j k : Fin 4) :
    pair (Y (A x)) (F A x i j *ᵥ e (A x) k) = -∑ l, N l * d l k i j := by
  apply mul_left_cancel₀ ne
  tensor_linear unfolding [wCurv, K, evalOne, pair, bil]
    [transpose_tau, ha.skew_F, hf, hk, hw.symm]

/-- The remaining slot of the tractor curvature from the divided field.
Through physical points, insert the parallel tractor decomposition into F I = 0
and cancel the scale. -/
lemma divided_cotton {A : Conn} {d : V 4 → T4 4} {N : V 4 → V 4} {x : V 4}
    (ha : Regular A 1 x) (hd : ContinuousAt d x) (hn : ContinuousAt N x)
    (h : ∃ᶠ y in 𝓝 x, K A y = 0 ∧
      ∃ u : ℝ, u ≠ 0 ∧ wCurv A y = u • d y ∧
        ∃ t : ℝ, ∀ i j, F A y i j *ᵥ (u • Y (A y) + t • X + evalOne (e (A y)) (N y)) = 0)
    (i j k : Fin 4) :
    pair (Y (A x)) (F A x i j *ᵥ e (A x) k) = -∑ l, N x l * d x l k i j := by
  have g := ha.of_le (show 0 ≤ (1 : ℕ∞ω) by decide)
  have left :=
    cd_pair (cd_Y g.cd ha.good.det)
      ((contDiffAt_pi.mp (contDiffAt_pi.mp (cd_F (k := 0) ha.cd) i) j).matrix_mulVec
        (contDiffAt_pi.mp (cd_e g.cd) k))
  simp only [continuousAt_pi] at hd hn
  refine tendsto_nhds_unique_of_frequently_eq left.continuousAt
    (tendsto_finsetSum _ (fun l _ => (hn l).tendsto.mul (hd l k i j))).neg
    ((h.and_eventually (ha.eventually (by decide))).mono ?_)
  rintro y ⟨⟨hk, u, ne, hw, t, hf⟩, hy⟩
  exact divided_cotton_at hy hk ne hw hf i j k

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Additional speed identities

For radially crossing a null hypersurface, the normal velocity is
best understood via the squared length of a conormal. We record a
factorization (`SpeedMetric.bil_eq_minSpeed_mul`), a derivative lemma
at the root, and the quadratic coercivity that comes from the curvature
of a section of the cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {n : ℕ} {g : Mat n n} {t p : V n}

lemma SpeedMetric.bil_eq_minSpeed_mul (h : SpeedMetric g t) (p : V n) :
    bil g⁻¹ p p = minSpeed g t p * (bil g⁻¹ t p - √(speedDisc g t p)) := by
  have a := h.bil_minCov p
  have b := h.minCov_null_all p
  rw [minCov, bil_sub_right, bil_smul_right] at a
  rw [minCov, bil_sub_self h.isSymm.inv, bil_smul_smul, bil_smul_right,
    bil_comm h.isSymm.inv p t] at b
  rarith [b, a * (minSpeed g t p)]

/-- Transverse derivative at a characteristic point with zero normal speed. -/
lemma hasDerivAt_minSpeed_root {G : ℝ → Mat n n} {P : ℝ → V n} {x a : ℝ}
    (hG : ContinuousAt G x) (hP : ContinuousAt P x)
    (h : ∀ᶠ y in 𝓝 x, SpeedMetric (G y) t)
    (hp : bil (G x)⁻¹ (P x) (P x) = 0) (hn : bil (G x)⁻¹ t (P x) < 0)
    (hd : HasDerivAt (fun y => bil (G y)⁻¹ (P y) (P y)) (a * (2 * bil (G x)⁻¹ t (P x))) x) :
    HasDerivAt (fun y => minSpeed (G y) t (P y)) a x := by
  let b y := bil (G y)⁻¹ t (P y) - √(speedDisc (G y) t (P y))
  have hx := h.self_of_nhds
  have hb : ContinuousAt b x :=
    ((hG.matrix_inv hx.det_ne).bil continuousAt_const hP).sub
      (hG.tendsto.speedDisc tendsto_const_nhds hP hx.det_ne).sqrt
  have e : 2 * bil (G x)⁻¹ t (P x) = b x := by
    dsimp [b, speedDisc]
    rw [hp, mul_zero, sub_zero, bil_comm hx.isSymm.inv (P x) t, Real.sqrt_sq_eq_abs,
      abs_of_neg hn, sub_neg_eq_add, two_mul]
  have hne : b x ≠ 0 := e ▸ mul_ne_zero two_ne_zero hn.ne
  have hv : minSpeed (G x) t (P x) = 0 := hx.minSpeed_zero_iff.mpr ⟨hp, hn.le⟩
  rw [e, hasDerivAt_iff_tendsto_slope] at hd
  rw [hasDerivAt_iff_tendsto_slope]
  have hl := hd.div (hb.tendsto.mono_left nhdsWithin_le_nhds) hne
  rw [mul_div_cancel_right₀ _ hne] at hl
  refine hl.congr' (mem_nhdsWithin_of_mem_nhds ?_)
  filter_upwards [h, hb.eventually_ne hne] with y hy hne
  rw [Pi.div_apply, slope_def_field, slope_def_field, hp, hv, sub_zero, sub_zero, div_right_comm,
    hy.bil_eq_minSpeed_mul]
  rw [mul_div_cancel_right₀ _ hne]

lemma SpeedData.dot_sub_eq (h : SpeedData g t p) (w : V n) :
    p ⬝ᵥ w - minSpeed g t p * (t ⬝ᵥ w) =
      -√(speedDisc g t p) * bil g (minVel g t p) w := by
  rw [← smul_eq_mul (minSpeed g t p) (t ⬝ᵥ w), ← smul_dotProduct, ← sub_dotProduct, ← minCov,
    ← bil_raise_left h.isSymm h.det_ne, h.minCov_raise, bil_smul_left, ← bil, h.bil_minCov]

/-- On the affine velocity hyperplane the linear objective loses at least
quadratically in distance from its minimizer. -/
lemma SpeedData.bil_diff_le (h : SpeedData g t p)
    {v : V n} (hv : bil g v v ≤ 0) (ht : t ⬝ᵥ v = 1) :
    √(speedDisc g t p) * bil g (v - minVel g t p) (v - minVel g t p) ≤
      2 * (p ⬝ᵥ v - minSpeed g t p) := by
  rw [bil_sub_self h.isSymm, h.minVel_null, bil_comm h.isSymm v (minVel g t p)]
  have e := h.dot_sub_eq v
  rw [ht] at e
  rarith [e, (Real.sqrt_nonneg (speedDisc g t p)) * hv]

/-- Tilting the minimizing velocity into the cone. -/
lemma SpeedData.bil_minVel_add_neg (h : SpeedData g t p)
    {w : V n} (ht : t ⬝ᵥ w = 0) (hp : p ⬝ᵥ w = 1)
    {δ : ℝ} (hl : 0 < δ) (hu : δ * √(speedDisc g t p) * bil g w w < 2) :
    bil g (minVel g t p + δ • w) (minVel g t p + δ • w) < 0 := by
  rw [bil_add_self h.isSymm, h.minVel_null, bil_smul_smul, bil_smul_right]
  have e := h.dot_sub_eq w
  rw [ht, hp] at e
  by_contra! he
  rarith [e * δ, hl * hu, (Real.sqrt_nonneg (speedDisc g t p)) * he]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

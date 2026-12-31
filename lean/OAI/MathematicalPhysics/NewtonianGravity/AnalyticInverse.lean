module

public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# A quantitative analytic inverse

`ABound.inverse`: obtain an analytic local inverse, with radius and bound
explicit in terms of `ABound` for the original map and a bound on the inverse
of its derivative at the center. We use `rootNear` to make the choice of the
local inverse independent of these estimates.

Proof of inversion: linearize once. For target y in radius δ, use source
variable x + (4C)•u, with C an inverse derivative bound; solve implicitly
for u with an analytic fixed point problem on matching radii δ. The nonlinear
error is controlled by quadratic Schwarz, giving a fixed point within
strictly less than half the radius with uniqueness in the ball. Thus even
after translating and scaling back we can identify this solution with
the radius-independent choice (`rootNear_eq_of_ball`).
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity

/-! ## Quadratic errors -/

theorem HolBound.schwarz_sq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {r s M : ℝ}
    (h : HolBound r f x M) (hz : f x = 0) (hd : HasFDerivAt f (0 : E →L[ℂ] F) x)
    (hs : s ≤ r) :
    HolBound s f x (M * (s / r) ^ 2) := by
  have hm : MapsTo f (ball x r) (closedBall (f x) M) := by
    intro y hy
    rw [hz, mem_closedBall, dist_zero_right]
    exact h.bound y hy
  have ho : (f · - f x) =o[𝓝 x] (fun w => ‖w - x‖ ^ 1) := by
    simpa only [zero_apply, sub_zero, pow_one] using hd.isLittleO.norm_right
  refine ⟨(h.shrink hs).analytic, fun y hy => ?_⟩
  have hy' := ball_subset_ball hs hy
  have hr := nonempty_ball.mp ⟨_, hy'⟩
  rw [← dist_zero_right, ← hz]
  exact (Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    h.analytic.differentiableOn hm ho hy').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg dist_nonneg hr.le)
        (div_le_div_of_nonneg_right (mem_ball.mp hy).le hr.le) _) (h.nonneg hr))

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x : E} {r s M : ℝ}

namespace ABound

open Cplx

theorem schwarz_sq
    (h : ABound r f x M) (hr : 0 < r) (hz : f x = 0)
    (hd : HasFDerivAt f (0 : E →L[ℝ] F) x) (hs : s ≤ r) :
    ABound s f x (M * (s / r) ^ 2) := by
  apply h.extend.schwarz_sq _ _ hs
  · rw [extend_ofReal, hz, ofReal_zero]
  · have hd' := (h.extend.analyticAt hr).differentiableAt
    have h₁ := hd'.hasFDerivAt
    rwa [fderiv_extend_ofReal hd', hd.fderiv, map_zero] at h₁

/-- Linear approximation error on a smaller ball. -/
theorem linear_error (h : ABound r f x M) (hr : 0 < r) (hs : s ≤ r) :
    ABound s (fun y => f y - f x - fderiv ℝ f x (y - x)) x
      (3 * M * (s / r) ^ 2) := by
  let A := fderiv ℝ f x
  have ha : ‖A‖ * r ≤ M := (le_div_iff₀ hr).mp (h.norm_fderiv_le hr)
  have he : ABound r (fun y => f y - f x - A (y - x)) x (3 * M) :=
    ((h.sub (const _)).sub (sub_center.clm A)).mono (by linarith only [ha, h.norm_le hr])
  refine he.schwarz_sq hr ?_ ?_ hs
  · rw [sub_self, sub_self, map_zero, sub_zero]
  · have h₁ : HasFDerivAt f A x := (h.analyticAt hr).differentiableAt.hasFDerivAt
    have h₂ : HasFDerivAt (fun y => A (y - x)) A x :=
      A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const _)
    exact sub_self A ▸ (h₁.sub_const _).sub h₂

/-! ## Inversion -/

variable {C δ : ℝ}

private theorem bound_error (hr : 0 < r) (hδ : 0 < δ)
    (h : 64 * M * C ^ 2 * δ ≤ r ^ 2) :
    3 * M * (4 * C * δ / r) ^ 2 ≤ 3 / 4 * δ := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hr)]
  linear_combination (3 / 4 * δ) * h

/-- Fixed-point map with frozen Newton inverse; displacement coordinates in units T=4C. -/
private def correction (f : E → F) (x : E) (T : ℝ) (w : F × E) : E :=
  let A := fderiv ℝ f x
  let y := x + T • w.2
  T⁻¹ • A.inverse (w.1 - f x - (f y - f x - A (y - x)))

private theorem correction_eq {T : ℝ} (hT : 0 < T)
    (hi : (fderiv ℝ f x).IsInvertible) (y : F) (u : E) :
    u = correction f x T (y, u) ↔ f (x + T • u) = y := by
  unfold correction
  rw [eq_inv_smul_iff₀ hT.ne', eq_comm, hi.inverse_apply_eq, add_sub_cancel_left,
    ← sub_add, add_eq_right, sub_eq_zero, sub_left_inj, eq_comm]

private theorem scaled {a : ℝ} (ha : 0 ≤ a) (h : ABound r f x M) :
    ABound r (fun y => a • f y) x (a * M) :=
  ((const a).smul h).mono (by rw [Real.norm_of_nonneg ha])

private theorem correction_bound
    (h : ABound r f x M) (hr : 0 < r) (hC : 0 < C)
    (hB : ‖(fderiv ℝ f x).inverse‖ ≤ C)
    (hδ : 0 < δ) (h₁ : 4 * C * δ ≤ r) (h₂ : 64 * M * C ^ 2 * δ ≤ r ^ 2) :
    ABound δ (correction f x (4 * C)) (f x, 0) (7 / 16 * δ) := by
  let T := 4 * C
  have hT : 0 < T := mul_pos (by norm_num) hC
  let A := fderiv ℝ f x
  let err := fun z => f z - f x - A (z - x)
  have he : ABound (T * δ) err x (3 / 4 * δ) :=
    (h.linear_error hr h₁).mono (bound_error hr hδ h₂)
  have hv : ABound δ (fun w : F × E => w.2) (f x, 0) δ := by
    exact (sub_center (r := δ) (x := (f x, (0 : E)))).snd.congr (fun _ _ => (sub_zero _).symm)
  let sh := fun w : F × E => x + T • w.2
  have hsh : sh (f x, 0) = x := by simp [sh]
  have he' : ABound δ (fun w => err (sh w)) (f x, 0) (3 / 4 * δ) := by
    refine comp (by rw [hsh]; exact he) ?_ (mul_pos hT hδ)
    rw [hsh]
    exact (hv.scaled hT.le).congr (fun _ _ => add_sub_cancel_left ..)
  refine (((sub_center.fst.sub he').clm A.inverse).scaled (inv_nonneg.mpr hT.le)).mono ?_
  rw [inv_mul_le_iff₀ hT]
  refine (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ δ + 3 / 4 * δ)).trans_eq ?_
  dsimp [T]
  ring

variable [CompleteSpace E]

/-- Quantitative local inverse theorem with analytic bounds.

Here `g y` means the near-`x` solution of `f z = y`. Any positive radius
`δ` with `4*C*δ ≤ r` and `64*M*C²*δ ≤ r²` can be used. -/
theorem inverse
    (h : ABound r f x M) (hr : 0 < r) (hC : 0 < C)
    (hi : (fderiv ℝ f x).IsInvertible) (hB : ‖(fderiv ℝ f x).inverse‖ ≤ C)
    (hδ : 0 < δ) (h₁ : 4 * C * δ ≤ r) (h₂ : 64 * M * C ^ 2 * δ ≤ r ^ 2) :
    let g := fun y => rootNear (fun z => f z - y) x
    ABound δ (fun y => g y - x) (f x) (2 * C * δ) ∧
      ∀ y ∈ ball (f x) δ, f (g y) = y ∧ ∀ z ∈ ball x (4 * C * δ), f z = y → z = g y := by
  intro g
  let T := 4 * C
  have hT : 0 < T := mul_pos (by norm_num) hC
  have hsmall : 7 / 16 * δ < δ / 2 := by linarith only [hδ]
  let q := fun y => rootNear (fun u => u - correction f x T (y, u)) 0
  obtain ⟨hq, hs⟩ := (h.correction_bound hr hC hB hδ h₁ h₂).fixed hδ hsmall
  change ABound δ q _ _ at hq
  let w := fun y => x + T • q y
  have hw (y : F) (hy : y ∈ ball (f x) δ) : f (w y) = y :=
    (correction_eq hT hi ..).mp (hs y hy).1
  have hu (y : F) (hy : y ∈ ball (f x) δ) (z : E) (hz : z ∈ ball x (T * δ))
      (he : f z = y) : z = w y := by
    let u := T⁻¹ • (z - x)
    have hzu : x + T • u = z := by
      rw [show T • u = z - x from smul_inv_smul₀ hT.ne' _, add_sub_cancel]
    have hun : ‖u‖ < δ := by
      unfold u
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_lt_iff₀ hT]
      exact mem_ball_iff_norm.mp hz
    have heq : u = q y := (hs y hy).2 u hun ((correction_eq hT hi ..).mpr (hzu ▸ he))
    exact hzu.symm.trans (congrArg (fun v => x + T • v) heq)
  have hg (y : F) (hy : y ∈ ball (f x) δ) : g y = w y := by
    have hd : dist (w y) x < T * δ / 2 := by
      unfold w
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT.le,
        mul_div_assoc]
      exact mul_lt_mul_of_pos_left ((hq.bound y hy).trans_lt hsmall) hT
    exact rootNear_eq_of_ball (sub_eq_zero.mpr (hw y hy)) ((lt_div_iff₀' zero_lt_two).mp hd)
      (fun z hz he => hu y hy z hz (sub_eq_zero.mp he))
  constructor
  · rw [show 2 * C * δ = T * (δ / 2) by dsimp [T]; ring]
    refine ((hq.mono hsmall.le).scaled hT.le).congr (fun y hy => ?_)
    rw [hg y hy]
    exact add_sub_cancel_left ..
  · intro y hy
    rw [hg y hy]
    exact ⟨hw y hy, hu y hy⟩

end ABound

/-! ## An alternative to bounding the inverse derivative directly -/

variable {A : E →L[ℝ] F} {C : ℝ}

theorem lower_bound_of_hasFDerivAt (hd : HasFDerivAt f A x)
    (h : ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (f y) (f x)) (v : E) :
    ‖v‖ ≤ C * ‖A v‖ := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (x + (0 : ℝ) • v) by rw [zero_smul, add_zero]]
    exact tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.smul
      tendsto_const_nhds)
  apply ge_of_tendsto (((hd.hasLineDerivAt v).tendsto_slope_zero.norm).const_mul C)
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t ht' ht0
  rw [norm_smul, norm_inv, mul_left_comm, le_inv_mul_iff₀ (norm_pos_iff.mpr ht0)]
  rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at ht'

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem inverse_bound_of_lower_bound
    (he : Module.finrank ℝ E = Module.finrank ℝ F)
    (hC : 0 ≤ C) (h : ∀ v, ‖v‖ ≤ C * ‖A v‖) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ C := by
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact norm_le_zero_iff.mp ((h v).trans_eq (by rw [hv, norm_zero, mul_zero]))
  have hs : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  have hinv : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩
  refine ⟨hinv, A.inverse.opNorm_le_bound hC fun v => ?_⟩
  exact (h _).trans_eq (by rw [hinv.self_apply_inverse])

/-- In equal dimensions, one can meet the derivative hypotheses of
`ABound.inverse` by a local lower-Lipschitz estimate at the center. -/
theorem inverse_bound_of_hasFDerivAt (hd : HasFDerivAt f A x)
    (he : Module.finrank ℝ E = Module.finrank ℝ F)
    (hC : 0 ≤ C) (h : ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (f y) (f x)) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ C :=
  inverse_bound_of_lower_bound he hC (lower_bound_of_hasFDerivAt hd h)

end OAI.MathematicalPhysics.NewtonianGravity

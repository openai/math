module

public import OAI.MathematicalPhysics.NewtonianGravity.Poly.Gauge
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth version of a collision-adapted gauge

We cut off the polyhedral gauge below by a constant, then convolve with a
small smooth mollifier. This retains convexity, Lipschitz bounds, and
tangency: when x is close (relative to the gauge) to a collision plane,
on the whole averaging ball we have supporting planes flat in all
collision-normal directions. Thus x minimizes the smoothed gauge along those
directions, so its derivative annihilates them.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Poly

open Set
open scoped ContDiff RealInnerProductSpace

variable {ι E F : Type*}

section Smooth
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

public structure SmoothGauge (Q : ι → E →L[ℝ] F) where
  g : E → ℝ
  recession : Gauge Q
  prox (x : E) : g x ∈ Icc (recession.g x) (recession.g x + 6)
  one_le (x : E) : 1 ≤ g x
  convex : ConvexOn ℝ univ g
  lipschitz : LipschitzWith recession.K g
  contDiff : ContDiff ℝ ∞ g
  c : ℝ
  c_pos : 0 < c
  tangent (i : ι) (x : E) (hx : ‖Q i x‖ ≤ c * g x)
    (v : E) (hv : ∀ a, Q i a = 0 → ⟪a, v⟫ = 0) : fderiv ℝ g x v = 0

namespace SmoothGauge

variable {Q : ι → E →L[ℝ] F} (G : SmoothGauge Q)

public lemma differentiable : Differentiable ℝ G.g := G.contDiff.differentiable (by simp)

public abbrev K : NNReal := G.recession.K

public lemma K_pos : 0 < (G.K : ℝ) := G.recession.K_pos
public lemma one_le_K : 1 ≤ (G.K : ℝ) := G.recession.one_le_K

public lemma lower (x : E) : ‖x‖ ≤ G.g x :=
  (G.recession.lower x).trans (G.prox x).1

public lemma norm_fderiv_le (x : E) : ‖fderiv ℝ G.g x‖ ≤ G.K :=
  norm_fderiv_le_of_lipschitz ℝ G.lipschitz

public lemma fderiv_le_sub (x v : E) :
    fderiv ℝ G.g x v ≤ G.g (x + v) - G.g x := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (v + x)
  have hp : HasDerivAt p v 0 := (add_sub_cancel_right v x) ▸ AffineMap.hasDerivAt_lineMap
  have h := (G.differentiable _).hasFDerivAt.comp_hasDerivAt _ hp
  have hle := (G.convex.comp_affineMap p).deriv_le_slope
    (mem_univ _) (mem_univ _) zero_lt_one h.differentiableAt
  rw [h.deriv, slope_def_field, sub_zero, div_one] at hle
  change fderiv ℝ G.g (p 0) v ≤ G.g (p 1) - G.g (p 0) at hle
  unfold p at hle
  rwa [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, add_comm] at hle

public lemma fderiv_le (x v : E) :
    fderiv ℝ G.g x v ≤ G.recession.g v := by
  by_contra! hv
  obtain ⟨t, ht⟩ := exists_gt (6 / (fderiv ℝ G.g x v - G.recession.g v))
  have hp := sub_pos.mpr hv
  have ht0 := (div_pos (by norm_num : (0 : ℝ) < 6) hp).trans ht
  rw [div_lt_iff₀ hp, mul_sub] at ht
  have h := G.fderiv_le_sub x (t • v)
  rw [map_smul, smul_eq_mul] at h
  have ha := G.recession.add_le x (t • v)
  rw [G.recession.smul ht0.le] at ha
  linarith only [ht, h, ha, (G.prox x).1, (G.prox (x + t • v)).2]

public lemma hessian_nonneg (x v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ G.g) x v v := by
  let d := fderiv ℝ G.g
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (v + x)
  have hp (t) : HasDerivAt p v t := (add_sub_cancel_right v x) ▸ AffineMap.hasDerivAt_lineMap
  have h (t) : HasDerivAt (G.g ∘ p) (d (p t) v) t :=
    (G.differentiable _).hasFDerivAt.comp_hasDerivAt _ (hp t)
  have mono : Monotone (fun t => d (p t) v) := by
    rw [← funext fun t => (h t).deriv]
    exact monotoneOn_univ.mp ((G.convex.comp_affineMap p).monotoneOn_deriv
      (fun t _ => (h t).differentiableAt))
  have hd : Differentiable ℝ d :=
    (G.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := ((hd _).hasFDerivAt.comp_hasDerivAt _ (hp 0)).clm_apply (hasDerivAt_const _ v)
  rw [show p 0 = x from AffineMap.lineMap_apply_zero _ _, map_zero, add_zero] at he
  rw [← he.deriv]
  exact mono.deriv_nonneg

end SmoothGauge
end Smooth

section Mollify

open MeasureTheory

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma mollify {K : NNReal} {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hl : LipschitzWith K f)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧ LipschitzWith K g ∧
      (∀ x, dist (g x) (f x) ≤ K * r) ∧
      ∀ x y, (∀ u : E, ‖u‖ < r → f (x - u) ≤ f (y - u)) → g x ≤ g y := by
  borelize E
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let μ : Measure E := .addHaar
  let m := φ.normed μ
  let F (x u : E) := m u * f (x - u)
  let g (x : E) := ∫ u, F x u ∂μ
  have mn (u) : 0 ≤ m u := φ.nonneg_normed _
  have mi : Integrable m μ := φ.integrable_normed
  have m1 : ∫ u, m u ∂μ = 1 := φ.integral_normed
  have hF (x) : Integrable (F x) μ :=
    (φ.continuous_normed.mul (hl.continuous.comp
      (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hl.continuous.locallyIntegrable
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    unfold g
    rw [← integral_smul, ← integral_smul, ← integral_add
      (show Integrable (fun u => a • F x u) μ from (hF x).smul a)
      (show Integrable (fun u => b • F y u) μ from (hF y).smul b)]
    refine integral_mono (hF _) (((hF x).smul a).add ((hF y).smul b)) fun u => ?_
    have he : a • (x - u) + b • (y - u) = a • x + b • y - u := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have h := hf.2 (mem_univ (x - u)) (mem_univ (y - u)) ha hb hab
    rw [he] at h
    refine (mul_le_mul_of_nonneg_left h (mn u)).trans ?_
    unfold F
    simp only [smul_eq_mul]
    rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]
  · apply LipschitzWith.of_le_add_mul
    intro x y
    have h (u) : f (x - u) ≤ f (y - u) + K * dist x y := by
      rw [← sub_le_iff_le_add', ← dist_sub_right x y u]
      exact (le_abs_self _).trans (hl.dist_le_mul ..)
    rw [← one_mul (K * dist x y)]
    rw [← m1, ← integral_mul_const]
    unfold g
    rw [← integral_add (hF y) (mi.mul_const _)]
    refine integral_mono (hF x) ((hF y).add (mi.mul_const _)) fun u => ?_
    unfold F
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h u) (mn u)
  · intro x
    refine φ.dist_normed_convolution_le hl.continuous.aestronglyMeasurable ?_
    intro y hy
    refine (hl.dist_le_mul ..).trans ?_
    exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg
  · intro x y h
    refine integral_mono (hF x) (hF y) fun u => ?_
    unfold F
    by_cases hu : m u = 0
    · rw [hu, zero_mul, zero_mul]
    have hmu : u ∈ Function.support (φ.normed μ) := hu
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmu
    exact mul_le_mul_of_nonneg_left (h u hmu) (mn u)

end Mollify

open Filter Topology

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma tangent_of_min {g : E → ℝ} (hg : Differentiable ℝ g)
    (x v : E) (h : ∀ t : ℝ, g x ≤ g (x + t • v)) :
    fderiv ℝ g x v = 0 := by
  let p (t : ℝ) := x + t • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h0 : p 0 = x := by dsimp [p]; rw [zero_smul, add_zero]
  have hm : IsLocalMin (g ∘ p) 0 :=
    Eventually.of_forall fun t => show g (p 0) ≤ _ from h0.symm ▸ h t
  have hd := (hg _).hasFDerivAt.comp_hasDerivAt _ hp
  rw [← h0, hm.hasDerivAt_eq_zero hd]

/-- Smooth the polyhedral gauge while retaining tangency. -/
public theorem Gauge.smooth {Q : ι → E →L[ℝ] F}
    [Finite ι] [FiniteDimensional ℝ E] (G : Gauge Q) :
    ∃ H : SmoothGauge Q, H.recession = G := by
  have hu : ∀ᶠ u in 𝓝 (0 : E), ∀ i, ‖Q i u‖ < G.c := by
    rw [eventually_all]
    intro i
    exact (Q i).continuous.norm.continuousAt.eventually (gt_mem_nhds (by
      simpa only [map_zero, norm_zero] using G.c_pos))
  obtain ⟨r, hr, hr1, hrQ⟩ : ∃ r : ℝ, 0 < r ∧ G.K * r ≤ 1 ∧
      ∀ ⦃u⦄, ‖u‖ < r → ∀ i, ‖Q i u‖ < G.c := by
    obtain ⟨s, hs, hsQ⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨min s (1 / G.K), lt_min hs (div_pos one_pos G.K_pos), ?_, ?_⟩
    · exact (le_div_iff₀' G.K_pos).mp (min_le_right ..)
    · intro u hu
      exact hsQ (by rw [Metric.mem_ball, dist_zero_right]; exact (lt_min_iff.mp hu).1)
  let f (x) := max (G.g x + 1) 5
  have fc : ConvexOn ℝ univ f :=
    (G.convex.add_const 1).sup (convexOn_const 5 convex_univ)
  have fl : LipschitzWith G.K f := by
    apply LipschitzWith.max_const
    simpa only [add_zero] using G.lipschitz.add (LipschitzWith.const 1)
  obtain ⟨g, gd, gc, gl, gp, gh⟩ := mollify fc fl hr
  have gprox (x) : |g x - f x| ≤ 1 := (gp x).trans hr1
  refine ⟨⟨g, G, ?_, ?_, gc, gl, gd, G.c / 4, div_pos G.c_pos (by norm_num), ?_⟩, rfl⟩
  · intro x
    constructor
    · linarith only [(abs_le.mp (gprox x)).1, show G.g x + 1 ≤ f x from le_max_left ..]
    · have h : f x ≤ G.g x + 5 :=
        max_le (add_le_add_right (by norm_num) _) (le_add_of_nonneg_left (G.nonneg x))
      linarith only [h, (abs_le.mp (gprox x)).2]
  · intro x
    linarith only [(abs_le.mp (gprox x)).1, show (5 : ℝ) ≤ f x from le_max_right ..]
  intro i x hx v hv
  refine tangent_of_min (gd.differentiable (by simp)) x v fun t => gh _ _ ?_
  intro u hu
  rcases le_total (G.g (x - u) + 1) 5 with hu' | hu'
  · exact (max_eq_right hu').le.trans (le_max_right ..)
  have fx : f (x - u) = G.g (x - u) + 1 := max_eq_left hu'
  obtain ⟨a, _, hax, ha, clear⟩ := G.support (x - u)
  have hz : Q i a = 0 := by
    by_contra hne
    have hg : g x ≤ 4 * (G.g (x - u) - 1) := by
      have h := gl.dist_le_mul x (x - u)
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel] at h
      have h' := (abs_le.mp h).2.trans
        ((mul_le_mul_of_nonneg_left hu.le G.K_pos.le).trans hr1)
      linarith only [h', (abs_le.mp (gprox (x - u))).2, fx, hu']
    have h := clear i hne
    rw [map_sub] at h
    linarith only [h, norm_sub_le (Q i x) (Q i u), hx, hrQ hu i,
      mul_le_mul_of_nonneg_left hg G.c_pos.le]
  rw [fx, ← hax, add_sub_right_comm]
  refine le_max_of_le_left (add_le_add_left ?_ _)
  have h := ha (x - u + t • v)
  rwa [inner_add_right, real_inner_smul_right, hv a hz, mul_zero, add_zero] at h

public theorem nonempty_smoothGauge (Q : ι → E →L[ℝ] F)
    [Finite ι] [FiniteDimensional ℝ E] : Nonempty (SmoothGauge Q) := by
  obtain ⟨G⟩ := nonempty_gauge Q
  obtain ⟨H, _⟩ := G.smooth
  exact ⟨H⟩

end OAI.MathematicalPhysics.NewtonianGravity.Poly

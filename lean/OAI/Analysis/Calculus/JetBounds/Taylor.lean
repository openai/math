module

public import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor estimates from jet bounds

Jet bounds of index σ=1 are especially useful: they give a Taylor remainder estimate
with geometric decay inside the indicated radius. With all orders available this implies
analyticity. Even at finite order k there are uses for the Taylor estimate and we have
the option of sacrificing some radius or constant to pass to σ=1.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

/-! ## Changing Gevrey index at finite order

Two options: at an amplitude cost, or at a radius cost (k+1)^Δσ. -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable {k : ℕ} {r A : ℝ} {f : E → F} {x : E} {s : Set E}

theorem JetBoundAt.one_of_two (h : JetBoundAt k 2 r f x A) :
    JetBoundAt k 1 r f x (k.factorial * A) := by
  refine ⟨h.smooth, le_trans ?_ (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))⟩
  unfold jetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hik : (i.factorial : ℝ) ≤ k.factorial :=
    Nat.cast_le.mpr <| Nat.factorial_le <| Finset.mem_range_succ_iff.mp hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hik (jetWeight_nonneg ..))
  norm_num [jetWeight]
  field_simp
  exact le_rfl

theorem JetBoundOn.one_of_two (h : JetBoundOn k 2 r f s A) :
    JetBoundOn k 1 r f s (k.factorial * A) :=
  fun x hx => (h x hx).one_of_two

end

section

variable {k l i : ℕ} {σ τ r s A : ℝ}
variable {f : E → F} {S : Set E} {x : E}

variable {b : ℝ}

theorem jetWeight_lower (hi : i ≤ k) (hb : 0 ≤ b) (hσ : σ ≤ max 1 τ + b) :
    jetWeight τ (r / (k + 1 : ℝ) ^ b) i ≤ jetWeight σ r i := by
  have hs : max 1 σ ≤ max 1 τ + b :=
    max_le ((le_max_left _ τ).trans (le_add_of_nonneg_right hb)) hσ
  have hf : (1 : ℝ) ≤ i.factorial := by exact_mod_cast i.factorial_pos
  have hi' : (i.factorial : ℝ) ≤ (k + 1 : ℝ) ^ i := by
    exact_mod_cast (Nat.factorial_le_pow i).trans
      (Nat.pow_le_pow_left (hi.trans (Nat.le_succ k)) i)
  have hd : (i.factorial : ℝ) ^ max 1 σ ≤ ((k + 1 : ℝ) ^ b) ^ i * i.factorial ^ max 1 τ := by
    refine (Real.rpow_le_rpow_of_exponent_le hf hs).trans ?_
    rw [Real.rpow_add (by positivity), mul_comm,
      ← Real.rpow_mul_natCast (by positivity), mul_comm b (i : ℝ),
      Real.rpow_natCast_mul (by positivity)]
    gcongr
  unfold jetWeight
  rw [← zero_div ((k + 1 : ℝ) ^ b), max_div_div_right (by positivity),
    div_pow, div_div, zero_div]
  gcongr

theorem jetNorm_lower (hb : 0 ≤ b) (hσ : σ ≤ max 1 τ + b) :
    jetNorm k τ (r / (k + 1 : ℝ) ^ b) f x ≤ jetNorm k σ r f x :=
  Finset.sum_le_sum fun _ hi => mul_le_mul_of_nonneg_right
    (jetWeight_lower (Finset.mem_range_succ_iff.mp hi) hb hσ) (norm_nonneg _)

theorem jetSeminorm_lower (hb : 0 ≤ b) (hσ : σ ≤ max 1 τ + b) :
    jetSeminorm k τ (r / (k + 1 : ℝ) ^ b) f x ≤ jetSeminorm k σ r f x :=
  sub_le_sub (jetNorm_lower hb hσ) le_rfl

theorem JetBoundAt.orderChange (hf : JetBoundAt k σ r f x A) (hb : 0 ≤ b) (hσ : σ ≤ max 1 τ + b) :
    JetBoundAt k τ (r / (k + 1 : ℝ) ^ b) f x A :=
  ⟨hf.smooth, (jetNorm_lower hb hσ).trans hf.le⟩

theorem JetBoundAt.lower (hf : JetBoundAt k 2 r f x A) (τ : ℝ) :
    JetBoundAt k τ (r / (k + 1 : ℝ)) f x A := by
  simpa using hf.orderChange (τ := τ) zero_le_one (by linarith [le_max_left 1 τ])

theorem JetBoundOn.orderChange (hf : JetBoundOn k σ r f S A) (hb : 0 ≤ b) (hσ : σ ≤ max 1 τ + b) :
    JetBoundOn k τ (r / (k + 1 : ℝ) ^ b) f S A :=
  fun x hx => (hf x hx).orderChange hb hσ

theorem JetBoundOn.lower (hf : JetBoundOn k 2 r f S A) (τ : ℝ) :
    JetBoundOn k τ (r / (k + 1 : ℝ)) f S A :=
  fun x hx => (hf x hx).lower τ

/-- Given a Gevrey-2 bound through order `k` at radius `b⁻¹ ≤ 1`, bound the
same jets at unit radius with Gevrey parameter `τ`. -/
theorem JetBoundOn.lower_unit (hf : JetBoundOn k 2 b⁻¹ f S A) (τ : ℝ) (hb : 1 ≤ b) :
    JetBoundOn k τ 1 f S ((b * (k + 1)) ^ k * A) := by
  have h := (hf.lower τ).scale (a := b * (k + 1))
    (one_le_mul_of_one_le_of_one_le hb (by simp))
  have : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  rwa [show b * (k + 1) * (b⁻¹ / (k + 1)) = 1 by field_simp] at h

end

/-! ## Taylor approximation -/

/-- Mean value estimate when only the derivative applied to the displacement is controlled. -/
theorem norm_sub_along_segment
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x y : X} {C : ℝ}
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z (y - x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C := by
  have hm {s} (hs : s ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x y s ∈ segment ℝ x y :=
    segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ hs
  simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => ((hf _ (hm hs)).hasFDerivAt.comp_hasDerivAt s
      AffineMap.hasDerivAt_lineMap).hasDerivWithinAt)
    (fun _ hs => hb _ (hm hs)) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

open Metric

/-- Unlike `ftaylorSeries`, includes reciprocal factorials. -/
def taylorSeries (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun i => (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f x

/-- Approximation through degree `k`, center `x`, displacement `y`. -/
def taylorApprox (k : ℕ) (f : E → F) (x y : E) : F :=
  ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f x (fun _ => y)

variable {f : E → F} {x y : E} {k : ℕ} {A r s : ℝ}

theorem taylorSeries_partialSum (k : ℕ) (f : E → F) (x y : E) :
    (taylorSeries f x).partialSum (k + 1) y = taylorApprox k f x y := rfl

theorem taylorApprox_succ :
    taylorApprox (k + 1) f x y = taylorApprox k f x y +
      ((k + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) f x (fun _ => y) :=
  Finset.sum_range_succ _ _

@[simp] theorem taylorApprox_zero : taylorApprox 0 f x y = f x := by simp [taylorApprox]

@[simp] theorem taylorApprox_zero_right : taylorApprox k f x 0 = f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [taylorApprox_succ, ih, ContinuousMultilinearMap.map_coord_zero _ 0 rfl, smul_zero, add_zero]

theorem taylorApprox_one : taylorApprox 1 f x y = f x + fderiv ℝ f x y := by
  simp [taylorApprox_succ]

private theorem weight_integral (k : ℕ) :
    (∫ t : ℝ in 0..1, (1 - t) ^ k) = ((k : ℝ) + 1)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (· ^ k), sub_self, sub_zero]
  simp [integral_pow]

variable [CompleteSpace F]

theorem norm_sub_taylorApprox
    (hf : ∀ z ∈ segment ℝ x (x + y), ContDiffAt ℝ (k + 1) f z)
    (h : ∀ z ∈ segment ℝ x (x + y), ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ A) :
    ‖f (x + y) - taylorApprox k f x y‖ ≤ A * ‖y‖ ^ (k + 1) / (k + 1).factorial := by
  have hm {t} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • y ∈ segment ℝ x (x + y) := by
    rw [segment_eq_image', add_sub_cancel_left]
    exact mem_image_of_mem _ ht
  rw [map_add_eq_sum_add_integral_iteratedFDeriv (fun _ ht => hf _ (hm ht)),
    taylorApprox, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  let B := A * ‖y‖ ^ (k + 1)
  have he : B / (k + 1).factorial =
      (k.factorial : ℝ)⁻¹ * (∫ t : ℝ in 0..1, (1 - t) ^ k * B) := by
    rw [intervalIntegral.integral_mul_const, weight_integral, Nat.factorial_succ]
    push_cast
    field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall ?_)
      ((show Continuous _ from ?_).intervalIntegrable _ _)) (by positivity)
  · intro t ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) _)
    apply le_trans (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le _ (b := ‖y‖) (by simp))
    exact mul_le_mul_of_nonneg_right (h _ (hm (Ioc_subset_Icc_self ht))) (by positivity)
  · fun_prop

theorem taylorApprox_of_high
    (hf : ∀ z ∈ segment ℝ x (x + y), ContDiffAt ℝ (k + 1) f z)
    (h : ∀ z ∈ segment ℝ x (x + y), iteratedFDeriv ℝ (k + 1) f z = 0) :
    taylorApprox k f x y = f (x + y) := by
  symm
  simpa [sub_eq_zero] using
    norm_sub_taylorApprox (A := 0) hf (fun z hz => by simp [h z hz])

theorem JetBoundOn.taylor_le (hf : JetBoundOn (k + 1) 1 r f (segment ℝ x (x + y)) A) (hr : 0 < r) :
    ‖f (x + y) - taylorApprox k f x y‖ ≤ A * (‖y‖ / r) ^ (k + 1) := by
  apply (norm_sub_taylorApprox ?_ (fun z hz => (hf z hz).iter_le hr le_rfl)).trans_eq
  · rw [max_self, Real.rpow_one, div_pow]
    field_simp
  · intro z hz
    simpa using (hf z hz).smooth

/-! ## Convergence -/

omit [CompleteSpace F] in
theorem le_radius_taylorSeries (hf : ∀ k, JetBoundAt k 1 r f x A) :
    ENNReal.ofReal r ≤ (taylorSeries f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ A
  intro k
  apply le_trans _ ((hf k).term le_rfl)
  rw [taylorSeries, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.coe_toNNReal', jetWeight, max_self, Real.rpow_one, max_comm r]
  exact le_of_eq (by ring)

theorem tendstoUniformlyOn_taylorApprox
    (hf : ∀ k, JetBoundOn k 1 r f (ball x r) A) (hs : 0 ≤ s) (hsr : s < r) :
    TendstoUniformlyOn (fun k => taylorApprox k f x) (fun y => f (x + y)) atTop
      (closedBall 0 s) := by
  have hr := hs.trans_lt hsr
  have hA := (hf 0 x (mem_ball_self hr)).nonneg
  have ht : Tendsto (fun k : ℕ => A * (s / r) ^ (k + 1)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat (f := fun k => A * (s / r) ^ k) 1).mpr
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le)
      ((div_lt_one hr).mpr hsr)).const_mul A
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk y hy
  apply lt_of_le_of_lt _ hk
  rw [dist_eq_norm]
  apply le_trans (((hf (k + 1)).subset ?_).taylor_le hr)
  · gcongr
    simpa using hy
  · exact (convex_ball _ _).segment_subset (mem_ball_self hr)
      (by simpa [mem_ball, dist_eq_norm] using closedBall_subset_ball hsr hy)

theorem powerSeries_of_jetNorm (hf : ∀ k, JetBoundOn k 1 r f (ball x r) A) (hr : 0 < r) :
    HasFPowerSeriesOnBall f (taylorSeries f x) x (ENNReal.ofReal r) := by
  have h := le_radius_taylorSeries (fun k => hf k x (mem_ball_self hr))
  refine ⟨h, ENNReal.ofReal_pos.mpr hr, ?_⟩
  intro y hy
  apply ((taylorSeries f x).summable (eball_subset_eball h hy)).hasSum_iff_tendsto_nat.mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hy' : ‖y‖ < r := by simpa [eball_ofReal] using hy
  exact (tendstoUniformlyOn_taylorApprox hf (norm_nonneg _) hy').tendsto_at (x := y) (by simp)

theorem analyticAt_of_jetNorm (hf : ∀ k, JetBoundOn k 1 r f (ball x r) A) (hr : 0 < r) :
    AnalyticAt ℝ f x :=
  (powerSeries_of_jetNorm hf hr).analyticAt

end JetBounds

end

end OAI.Analysis.Calculus

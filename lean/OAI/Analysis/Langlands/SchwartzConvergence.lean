module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise convergence under Schwartz bounds

In a family of Schwartz functions whose every seminorm is eventually bounded,
pointwise convergence to a Schwartz function implies convergence in Schwartz
space. This module includes the elementary interpolation estimates used.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A sup norm interpolation estimate for the derivative, in terms of a bound
for the function and a Lipschitz constant for its derivative. -/
lemma norm_fderiv_interpolation {f : E → F} (hf : Differentiable ℝ f)
    {A B : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * ‖x - y‖)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / r + B * r := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + r • v
  have hy : y - x = r • v := add_sub_cancel_left ..
  have hd : ‖y - x‖ = r := by rw [hy, norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
  have he : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * r * ‖y - x‖ :=
    (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hf z)
      (fun z hz ↦ (hb z x).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hB))
      (Metric.mem_closedBall_self hr.le)
      (by simp [dist_eq_norm, hd])
  have hl := norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y - x))
  rw [hd] at he
  replace hl := hl.trans (add_le_add ((norm_sub_le ..).trans (add_le_add (hA y) (hA x))) he)
  rw [sub_sub_cancel, hy, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at hl
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith

local notation "p" => SchwartzMap.seminorm ℝ

lemma schwartz_jet_lipschitz (f : 𝓢(E, F)) (n : ℕ) (x y : E) :
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ p 0 (n + 1) f * ‖x - y‖ := by
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun _ _ ↦ f.smooth'.differentiable_iteratedFDeriv (m := n)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) _)
    (fun z _ ↦ ?_) (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_fderiv_iteratedFDeriv]
  simpa only [pow_zero, one_mul] using! f.le_seminorm ℝ 0 (n+1) z

lemma schwartz_lipschitz (f : 𝓢(E, F)) (x y : E) :
    ‖f x - f y‖ ≤ p 0 1 f * ‖x - y‖ := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] using schwartz_jet_lipschitz f 0 x y

lemma schwartz_deriv_interpolation (f : 𝓢(E, F)) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    p 0 (n + 1) f ≤ 2 * p 0 n f / r + p 0 (n + 2) f * r := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  rw [pow_zero, one_mul, ← norm_fderiv_iteratedFDeriv]
  apply norm_fderiv_interpolation (f.smooth'.differentiable_iteratedFDeriv (m := n)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)))
    _ (apply_nonneg ..) _ hr
  · intro y
    simpa only [pow_zero, one_mul] using! f.le_seminorm ℝ 0 n y
  · intro x y
    rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply,
      ← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm]
    exact schwartz_jet_lipschitz f (n + 1) x y

lemma schwartz_weight_interpolation (f : 𝓢(E, F)) (k n : ℕ) {r : ℝ} (hr : 0 < r) :
    p k n f ≤ r ^ k * p 0 n f + p (k + 1) n f / r := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  rcases le_total ‖x‖ r with h|h
  · refine le_add_of_le_of_nonneg (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) ?_
      (norm_nonneg _) (by positivity)) (by positivity)
    simpa using f.le_seminorm ℝ 0 n x
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ hr).2 ?_)
    rw [mul_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _))
      (by simpa only [pow_succ] using f.le_seminorm ℝ (k + 1) n x)

lemma schwartz_sample_bound [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, ∀ f : 𝓢(E, F), p 0 0 f ≤
      ∑ x ∈ s, ‖f x‖ + p 0 1 f * r + p 1 0 f * r := by
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : E) r⁻¹).elim_finite_subcover
    (fun x : E ↦ Metric.ball x r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨s, fun f ↦ SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity) fun x ↦ ?_⟩
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
  rcases le_total ‖x‖ r⁻¹ with h|h
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (by simpa using h))
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← add_sub_cancel (f y) (f x)]
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact (norm_add_le ..).trans (add_le_add
      (Finset.single_le_sum (fun z _ ↦ norm_nonneg (f z)) hy)
      ((schwartz_lipschitz f x y).trans (mul_le_mul_of_nonneg_left hxy.le (apply_nonneg ..))))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← div_le_iff₀ hr, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      (by simpa using f.le_seminorm ℝ 1 0 x)

variable {ι : Type*} {l : Filter ι}

/-- Two-step squeeze, first taking the limit in `l`, then in a parameter tending to zero. -/
private lemma squeeze_two_step {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {C : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∃ v : ι → ℝ, Tendsto v l (𝓝 (C * r)) ∧ u ≤ᶠ[l] v) :
    Tendsto u l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ ha ↦ Eventually.of_forall fun i ↦ ha.trans_le (hu i), fun b hb ↦ ?_⟩
  have : Tendsto (C * ·) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) ((show Tendsto (fun r : ℝ ↦ r) (𝓝 0) (𝓝 0) from tendsto_id).const_mul C)
  obtain ⟨r, hr, hb'⟩ := (eventually_mem_nhdsWithin.and (this.eventually (gt_mem_nhds hb))).exists
  obtain ⟨v, hv, huv⟩ := h r hr
  filter_upwards [huv, hv.eventually (gt_mem_nhds hb')] with i hi hi'
  exact hi.trans_lt hi'

variable {f : ι → 𝓢(E, F)}

/-- Pointwise convergence to zero implies convergence in Schwartz space if each
seminorm is eventually bounded. -/
theorem tendsto_zero_schwartz [FiniteDimensional ℝ E]
    (hb : ∀ k n, ∃ C, ∀ᶠ i in l, p k n (f i) ≤ C)
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have hder (n : ℕ) : Tendsto (fun i ↦ p 0 n (f i)) l (𝓝 0) := by
    induction n with
    | zero =>
      obtain ⟨C, hC⟩ := hb 0 1
      obtain ⟨D, hD⟩ := hb 1 0
      refine squeeze_two_step (C := C + D) (fun _ ↦ apply_nonneg ..) fun r hr ↦ ?_
      obtain ⟨s, hs⟩ := schwartz_sample_bound (E := E) (F := F) hr
      refine ⟨fun i ↦ ∑ x ∈ s, ‖f i x‖ + C * r + D * r, ?_, ?_⟩
      · simpa [add_mul] using
          ((tendsto_finsetSum s (fun x _ ↦ (h x).norm)).add_const (C * r)).add_const (D * r)
      · filter_upwards [hC, hD] with i hi hi'
        exact (hs _).trans (by gcongr)
    | succ n ih =>
      obtain ⟨C, hC⟩ := hb 0 (n + 2)
      refine squeeze_two_step (C := C) (fun _ ↦ apply_nonneg ..) fun r hr ↦ ?_
      refine ⟨fun i ↦ 2 * p 0 n (f i) / r + C * r, ?_, ?_⟩
      · simpa using ((ih.const_mul 2).div_const r).add_const (C * r)
      · filter_upwards [hC] with i hi
        exact (schwartz_deriv_interpolation _ n hr).trans (by gcongr)
  have hall (k n : ℕ) : Tendsto (fun i ↦ p k n (f i)) l (𝓝 0) := by
    obtain ⟨C, hC⟩ := hb (k + 1) n
    refine squeeze_two_step (C := C) (fun _ ↦ apply_nonneg ..) fun r hr ↦ ?_
    refine ⟨fun i ↦ r⁻¹ ^ k * p 0 n (f i) + C * r, ?_, ?_⟩
    · simpa using ((hder n).const_mul (r⁻¹ ^ k)).add_const (C * r)
    · filter_upwards [hC] with i hi
      exact (schwartz_weight_interpolation _ k n (inv_pos.mpr hr)).trans (by
        rw [div_inv_eq_mul]; gcongr)
  rw [(schwartz_withSeminorms ℝ ..).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  simp only [sub_zero]
  exact (hall k n).eventually (gt_mem_nhds hε)

/-- Pointwise convergence implies convergence in Schwartz space if each seminorm
is eventually bounded. -/
theorem tendsto_schwartz [FiniteDimensional ℝ E] {g : 𝓢(E, F)}
    (hb : ∀ k n, ∃ C, ∀ᶠ i in l, p k n (f i) ≤ C)
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto f l (𝓝 g) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_schwartz
  · intro k n
    obtain ⟨C, hC⟩ := hb k n
    refine ⟨C + p k n g, ?_⟩
    filter_upwards [hC] with i hi
    exact (map_sub_le_add ..).trans (by gcongr)
  · exact fun x ↦ tendsto_sub_nhds_zero_iff.mpr (h x)

end OAI.Analysis.Langlands

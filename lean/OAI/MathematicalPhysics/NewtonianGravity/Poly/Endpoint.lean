module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.Poly.Gauge
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Finite- and infinite-time classical alternatives

Abstract formulation shared by Paper I, §2.1 (with rate) and Paper V,
§§3 and 6 (with different powers permitted for different interactions).
In n-body applications take mass-orthonormal position coordinates on
`E`, physical space `F`, and `Q i` a pair difference map.
The component of Newtonian acceleration due to that pair is orthogonal
to `ker (Q i)` because displacements in the kernel translate the two
particles equally.

We unify the convexity arguments. We use Paper V's tangent polyhedral
approximants; instead of the specific family indexed by subsets in Paper I,
we use the more general polyhedral gauges with gradients tangent to nearby
collision planes. We take the perspective transform (cf. the compactification
in Paper V, Lemma on asymptotic mean velocity) to bring infinity to a finite
endpoint. Specifically:

* Write s for time remaining (finite case) or reciprocal time (infinite
  case); in the latter case divide position by time. In either case the
  resulting position x satisfies a common model assumption at 0, with
  a power scale governed by an exponent β strictly between 0 and 1:
  we may bound acceleration in any direction tangent to the planes
  that x approaches closer than order s^β.
* Use a maximum principle directly on G(x-y) minus the power barrier K s^β
  (compare the curvature correction of Paper I). Where this is positive
  there is strictly positive curvature of a supporting piece, if the center y
  is either zero or the limit position. Hence a cluster point z gives
  G(x-y) ≤ G(z-y) + K s^β.
* Setting y = 0, gauges then agree at all cluster points, which finishes
  the qualitative alternative by separation just as in Paper V. Setting
  y = z after this, the same inequality gives the rate.

The results are `IsMotion.finite` and `IsMotion.infinite`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Poly

open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The equation and force bounds we need near an end. -/
@[expose] public def IsMotion (Q : ι → E →L[ℝ] F) (α : ι → ℝ) (x : ℝ → E) (l : Filter ℝ) : Prop :=
  ∃ (v : ℝ → E) (f : ℝ → ι → E) (C : ℝ), 0 < C ∧
    ∀ᶠ t in l, HasDerivAt x (v t) t ∧ HasDerivAt v (∑ i, f t i) t ∧
      ∀ i, ‖f t i‖ ≤ C * ‖Q i (x t)‖ ^ (-1 - α i) ∧
        ∀ a, Q i a = 0 → ⟪a, f t i⟫ = 0

variable {Q : ι → E →L[ℝ] F} {α : ι → ℝ} {x : ℝ → E}

section Maximum

lemma second_deriv_nonpos {f f' : ℝ → ℝ} {s w : ℝ} (hm : IsLocalMax f s)
    (h : ∀ᶠ t in 𝓝 s, HasDerivAt f (f' t) t)
    (h' : HasDerivAt f' w s) : w ≤ 0 := by
  have he : deriv f =ᶠ[𝓝 s] f' := h.mono fun _ ht => ht.deriv
  rw [← h'.deriv, ← he.deriv_eq]
  by_contra! hpos
  have hn := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero h.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 s] fun _ => f s := by
    filter_upwards [hm, hn] with _ ht ht' using le_antisymm ht ht'
  rw [hc.deriv.deriv_eq, deriv_const', deriv_const] at hpos
  exact lt_irrefl _ hpos

lemma le_of_max {f : ℝ → ℝ} {r b : ℝ}
    (hc : ContinuousOn f (Ioc 0 r))
    (hr : f r ≤ b)
    (h₀ : ∀ d, b < d → ∃ᶠ s in 𝓝[>] (0 : ℝ), f s < d)
    (hm : ∀ s ∈ Ioo 0 r, IsLocalMax f s → f s ≤ b) :
    ∀ s ∈ Ioo 0 r, f s ≤ b := by
  intro s hs
  by_contra! h
  obtain ⟨l, hl, hl'⟩ := ((h₀ _ h).and_eventually (Ioo_mem_nhdsGT hs.1)).exists
  obtain ⟨u, hu, hu_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hl'.2.trans hs.2).le)
    (hc.mono (Icc_subset_Ioc_left hl'.1))
  have hsu := hu_max (show s ∈ Icc l r from ⟨hl'.2.le, hs.2.le⟩)
  have hlu : l < u := hu.1.lt_of_ne fun e => (hl.trans_le hsu).ne (congrArg f e)
  have hur : u < r := hu.2.lt_of_ne fun e => (hr.trans_lt (h.trans_le hsu)).ne (congrArg f e.symm)
  exact (h.trans_le hsu).not_ge (hm u ⟨hl'.1.trans hlu, hur⟩
    (hu_max.isLocalMax (Icc_mem_nhds hlu hur)))

end Maximum

/-- A one-sided acceleration bound except at planes close to x. At the
latter we can still use the bound in directions tangent to the plane. -/
def AccBound (Q : ι → E →L[ℝ] F) (β c D C s : ℝ) (x w : E) : Prop :=
  ∀ a : E, ‖a‖ ≤ D →
    (∀ i, Q i a ≠ 0 → c * s ^ β ≤ ‖Q i x‖) →
    -(C * s ^ (β - 2)) ≤ ⟪a, w⟫

/-- Common setting for both alternatives. -/
def Model (Q : ι → E →L[ℝ] F) (β : ℝ) (x : ℝ → E) : Prop :=
  ∀ c D : ℝ, 0 < c → 0 ≤ D → ∃ (C : ℝ) (v : ℝ → E),
    ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt x (v s) s ∧
      ∃ w, HasDerivAt v w s ∧ AccBound Q β c D C s (x s) w

namespace Model

variable {β : ℝ} {y z : E}

lemma curvature {s K : ℝ} (hs : 0 < s) {a w : E} {v : ℝ → E}
    (hm : IsLocalMax (fun t => ⟪a, x t - y⟫ - K * t ^ β) s)
    (hx : ∀ᶠ t in 𝓝 s, HasDerivAt x (v t) t)
    (hv : HasDerivAt v w s) :
    ⟪a, w⟫ ≤ -(K * (β * (1 - β)) * s ^ (β - 2)) := by
  have hd : ∀ᶠ t in 𝓝 s, HasDerivAt (fun r => ⟪a, x r - y⟫ - K * r ^ β)
      (⟪a, v t⟫ - K * (β * t ^ (β - 1))) t := by
    filter_upwards [hx, lt_mem_nhds hs] with t hxt ht
    exact ((innerSL ℝ a).hasFDerivAt.comp_hasDerivAt _ (hxt.sub_const y)).sub
      ((Real.hasDerivAt_rpow_const (.inl ht.ne')).const_mul K)
  have hdd : HasDerivAt (fun t => ⟪a, v t⟫ - K * (β * t ^ (β - 1)))
      (⟪a, w⟫ - K * (β * ((β - 1) * s ^ (β - 1 - 1)))) s :=
    ((innerSL ℝ a).hasFDerivAt.comp_hasDerivAt _ hv).sub
      (((Real.hasDerivAt_rpow_const (.inl hs.ne')).const_mul β).const_mul K)
  have h := sub_nonpos.mp (second_deriv_nonpos hm hd hdd)
  rwa [mul_assoc, mul_assoc, ← mul_neg, ← mul_neg, ← neg_mul, neg_sub,
    show β - 2 = β - 1 - 1 by ring]

omit [Fintype ι] in
/-- No positive local maximum for the corrected gauge above the barrier
scale. At such a maximum, a supporting piece would violate the second
derivative test. -/
lemma barrier (G : Gauge Q) {s C K : ℝ} {v : ℝ → E} {w : E}
    (hs : 0 < s) (hk : 1 ≤ K) (hK : C < K * (β * (1 - β)))
    (hx : ∀ᶠ t in 𝓝 s, HasDerivAt x (v t) t)
    (hv : HasDerivAt v w s)
    (hw : AccBound Q β G.c G.K C s (x s) w)
    (hy : ∀ i, Q i y ≠ 0 → G.c * s ^ β ≤ ‖Q i (x s)‖)
    (hm : IsLocalMax (fun t => G.g (x t - y) - K * t ^ β) s) :
    G.g (x s - y) - K * s ^ β ≤ 0 := by
  by_contra! h
  obtain ⟨a, ha, hsupp, hall, clear⟩ := G.support (x s - y)
  have hm' : IsLocalMax (fun t => ⟪a, x t - y⟫ - K * t ^ β) s := by
    filter_upwards [hm] with t ht
    rw [hsupp]
    exact (sub_le_sub_right (hall _) _).trans ht
  have hg : s ^ β ≤ G.g (x s - y) :=
    (le_mul_of_one_le_left (Real.rpow_nonneg hs.le _) hk).trans (sub_pos.mp h).le
  apply not_lt_of_ge ((hw a ha ?_).trans (curvature hs hm' hx hv))
  · exact neg_lt_neg (mul_lt_mul_of_pos_right hK (Real.rpow_pos_of_pos hs _))
  · intro i hi
    by_cases hyi : Q i y = 0
    · have hci := clear i hi
      rw [map_sub, hyi, sub_zero] at hci
      exact (mul_le_mul_of_nonneg_left hg G.c_pos.le).trans hci
    · exact hy i hyi

local notation "L" => 𝓝[>] (0 : ℝ)

lemma tendsto_pow (hb : 0 < β) (K : ℝ) :
    Tendsto (fun s => K * s ^ β) L (𝓝 0) := by
  have h : Tendsto (fun s => s) L (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [Real.zero_rpow hb.ne', mul_zero] using
    (h.rpow_const (Or.inr hb.le)).const_mul K

lemma other_planes (G : Gauge Q) (hb : 0 < β) (hy : y = 0 ∨ Tendsto x L (𝓝 y)) :
    ∀ᶠ s in L, ∀ i, Q i y ≠ 0 → G.c * s ^ β ≤ ‖Q i (x s)‖ := by
  rw [eventually_all]
  intro i
  by_cases hi : Q i y = 0
  · exact Eventually.of_forall fun s h => (h hi).elim
  rcases hy with h | h
  · exact (hi (by rw [h, map_zero])).elim
  · have hq := (Q i).continuous.norm.continuousAt.tendsto.comp h
    exact ((tendsto_pow hb G.c).eventually_lt hq (norm_pos_iff.mpr hi)).mono
      fun _ h _ => h.le

/-- Compare the corrected gauge to its value at any finite cluster point z.
The left boundary condition is available only along that cluster; this
suffices for a maximum principle. The center y can be zero, or (once known
to exist) the limiting position. -/
lemma bound (h : Model Q β x) (hb : β ∈ Ioo 0 1)
    (hz : MapClusterPt z L x) (G : Gauge Q)
    (hy : y = 0 ∨ Tendsto x L (𝓝 y)) :
    ∃ K : ℝ, ∀ᶠ s in L, G.g (x s - y) ≤ G.g (z - y) + K * s ^ β := by
  obtain ⟨C, v, hv⟩ := h G.c G.K G.c_pos G.K_pos.le
  obtain ⟨r, hr, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hv.and (other_planes G hb.1 hy))
  obtain ⟨K, hk, hK, hKr⟩ :
      ∃ K : ℝ, 1 ≤ K ∧ C < K * (β * (1 - β)) ∧ G.g (x r - y) ≤ K * r ^ β := by
    simp only [← div_lt_iff₀ (mul_pos hb.1 (sub_pos.mpr hb.2)),
      ← div_le_iff₀ (Real.rpow_pos_of_pos hr β)]
    exact ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (eventually_ge_atTop _))).exists
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  have hb0 : 0 ≤ G.g (z - y) := (norm_nonneg _).trans (G.lower _)
  have gc : Continuous (fun u => G.g (u - y)) :=
    G.continuous.comp (continuous_id'.sub continuous_const)
  have hle := le_of_max (r := r) (b := G.g (z - y))
    (f := fun s => G.g (x s - y) - K * s ^ β)
  refine ⟨K, ?_⟩
  suffices ∀ s ∈ Ioo 0 r, G.g (x s - y) - K * s ^ β ≤ G.g (z - y) by
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs using sub_le_iff_le_add.mp (this s hs)
  apply hle
  · intro s hs
    exact ((gc.continuousAt.comp (H hs).1.1.continuousAt).sub
      (continuousAt_const.mul (continuousAt_id.rpow_const (.inl hs.1.ne')))).continuousWithinAt
  · exact (sub_nonpos.mpr hKr).trans hb0
  · intro d hd
    have hf := hz.frequently (gc.continuousAt.eventually (gt_mem_nhds hd))
    refine (hf.and_eventually self_mem_nhdsWithin).mono fun s hs => lt_of_le_of_lt ?_ hs.1
    exact sub_le_self _ (mul_nonneg hk0 (Real.rpow_nonneg (le_of_lt hs.2) _))
  · intro s hs hm
    obtain ⟨⟨_, w, hw, hacc⟩, hother⟩ := H (Ioo_subset_Ioc_self hs)
    refine (barrier G hs.1 hk hK ?_ hw hacc hother hm).trans hb0
    filter_upwards [Ioc_mem_nhds hs.1 hs.2] with _ ht using (H ht).1.1

lemma eventually_lt (h : Model Q β x) (hb : β ∈ Ioo 0 1)
    (hz : MapClusterPt z L x) (G : Gauge Q) {d : ℝ} (hd : G.g z < d) :
    ∀ᶠ s in L, G.g (x s) < d := by
  obtain ⟨K, hk⟩ := h.bound hb hz G (.inl rfl)
  simp only [sub_zero] at hk
  filter_upwards [hk, (tendsto_pow hb.1 K).eventually (gt_mem_nhds (sub_pos.mpr hd))]
    with s h1 h2 using h1.trans_lt (lt_sub_iff_add_lt'.mp h2)

lemma gauge_le (h : Model Q β x) (hb : β ∈ Ioo 0 1)
    (hy : MapClusterPt y L x) (hz : MapClusterPt z L x) (G : Gauge Q) :
    G.g y ≤ G.g z := by
  by_contra! hlt
  obtain ⟨d, hd, hdy⟩ := exists_between hlt
  exact (hy.frequently (G.continuous.continuousAt.eventually (lt_mem_nhds hdy)))
    ((h.eventually_lt hb hz G hd).mono fun _ h => h.not_gt)

lemma alternative [FiniteDimensional ℝ E] (h : Model Q β x) (hb : β ∈ Ioo 0 1) :
    Tendsto (fun s => ‖x s‖) L atTop ∨
      ∃ z, Tendsto x L (𝓝 z) ∧ ∃ K : ℝ, ∀ᶠ s in L, ‖x s - z‖ ≤ K * s ^ β := by
  refine or_iff_not_imp_left.mpr fun hnot => ?_
  rw [tendsto_atTop] at hnot
  obtain ⟨b, hb'⟩ := not_forall.mp hnot
  have hf : ∃ᶠ s in L, x s ∈ Metric.closedBall 0 b :=
    (not_eventually.mp hb').mono fun _ hs => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_not_ge hs
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall ..).exists_mapClusterPt_of_frequently hf
  obtain ⟨G⟩ := nonempty_gauge Q
  have hx : Tendsto x L (𝓝 z) := by
    obtain ⟨d, hd⟩ := exists_gt (G.g z)
    refine (isCompact_closedBall 0 d).tendsto_nhds_of_unique_mapClusterPt ?_ fun y _ hy =>
      eq_of_gauge Q (fun G => le_antisymm (h.gauge_le hb hy hz G) (h.gauge_le hb hz hy G))
    filter_upwards [h.eventually_lt hb hz G hd] with s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (G.lower _).trans hs.le
  obtain ⟨K, hk⟩ := h.bound hb hz G (.inr hx)
  simp only [sub_self, G.zero, zero_add] at hk
  exact ⟨z, hx, K, hk.mono fun _ hs => (G.lower _).trans hs⟩

end Model

/-- Scalar part of the scaling argument: a safe distance at the new
scale guarantees a bound on a negative power of the original distance. -/
lemma scale_power {s β c r p q a : ℝ} (hs : s ∈ Ioc 0 1) (hc : 0 < c)
    (ha : a ≤ 0) (he : β - 2 ≤ (β - p) * a + q)
    (hr : c * s ^ β ≤ s ^ p * r) :
    r ^ a * s ^ q ≤ c ^ a * s ^ (β - 2) := by
  have sp := Real.rpow_pos_of_pos hs.1
  have hl : c * s ^ (β - p) ≤ r := by
    rwa [Real.rpow_sub hs.1, ← mul_div_assoc, div_le_iff₀' (sp p)]
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hc (sp _)) hl ha
  rw [Real.mul_rpow hc.le (sp _).le, ← Real.rpow_mul hs.1.le] at h
  refine (mul_le_mul_of_nonneg_right h (sp q).le).trans ?_
  rw [mul_assoc, ← Real.rpow_add hs.1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 he)
    (Real.rpow_nonneg hc.le _)

lemma acc_scale {s β c D C : ℝ} (p q : ℝ) {x : E} {f : ι → E}
    (hc : 0 < c) (hD : 0 ≤ D) (hC : 0 < C)
    (hα : ∀ i, -1 - α i ≤ 0 ∧ β - 2 ≤ (β - p) * (-1 - α i) + q)
    (hs : s ∈ Ioc 0 1)
    (hf : ∀ i, ‖f i‖ ≤ C * ‖Q i x‖ ^ (-1 - α i) ∧
      ∀ a, Q i a = 0 → ⟪a, f i⟫ = 0) :
    AccBound Q β c D (∑ i, D * C * c ^ (-1 - α i)) s
      (s ^ p • x) (s ^ q • ∑ i, f i) := by
  intro a ha clear
  rw [neg_le, real_inner_smul_right, mul_comm, inner_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have sp := Real.rpow_nonneg hs.1.le
  by_cases hi : Q i a = 0
  · rw [(hf i).2 a hi, zero_mul, neg_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hD hC.le)
      (Real.rpow_nonneg hc.le _)) (sp _)
  have hr := clear i hi
  rw [map_smul, norm_smul, Real.norm_of_nonneg (sp _)] at hr
  rw [← neg_mul]
  refine (mul_le_mul_of_nonneg_right
    ((neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul ha (hf i).1 (norm_nonneg _) hD))) (sp _)).trans ?_
  rw [← mul_assoc, mul_assoc, mul_assoc (D * C)]
  exact mul_le_mul_of_nonneg_left (scale_power hs hc (hα i).1 (hα i).2 hr)
    (mul_nonneg hD hC.le)

lemma exponent {b : ℝ} (hb : 0 < b) :
    2 / (2 + b) ∈ Ioo (0 : ℝ) 1 ∧ (2 / (2 + b)) * (2 + b) = 2 := by
  have h := add_pos zero_lt_two hb
  exact ⟨⟨div_pos zero_lt_two h, (div_lt_one h).mpr (lt_add_of_pos_right _ hb)⟩,
    div_mul_cancel₀ _ h.ne'⟩

/-- Either the norm tends to infinity at a finite endpoint or the position
converges at the stated rate. Here take `b` the *largest* power. -/
public theorem IsMotion.finite [FiniteDimensional ℝ E] {T : ℝ}
    (hx : IsMotion Q α x (𝓝[<] T)) {b : ℝ} (hb : 0 < b) (hα : ∀ i, α i ∈ Ioc 0 b) :
    Tendsto (fun t => ‖x t‖) (𝓝[<] T) atTop ∨
    ∃ y : E, Tendsto x (𝓝[<] T) (𝓝 y) ∧
      (fun t => x t - y) =O[𝓝[<] T] (fun t => (T - t) ^ (2 / (2 + b))) := by
  have h₁ : Tendsto (fun s => T - s) (𝓝[>] 0) (𝓝[<] T) := by
    suffices Tendsto (fun s => T - s) (𝓝[>] 0) (𝓝[<] (T - 0)) by rwa [sub_zero] at this
    exact (continuous_const.sub continuous_id').continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hs => sub_lt_sub_left hs T)
  have h₂ : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    rw [← sub_self T]
    exact (continuous_const.sub continuous_id').continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ ht => sub_lt_sub_left ht T)
  let β := 2 / (2 + b)
  obtain ⟨hβ, he⟩ := exponent hb
  have hp (i) : -1 - α i ≤ 0 ∧ β - 2 ≤ (β - 0) * (-1 - α i) + 0 := by
    constructor
    · exact sub_nonpos.mpr ((neg_nonpos.mpr zero_le_one).trans (hα i).1.le)
    · linarith only [he, mul_le_mul_of_nonneg_left (hα i).2 hβ.1.le]
  have hm : Model Q β (fun s => x (T - s)) := by
    obtain ⟨v, f, C, hC, hv⟩ := hx
    intro c D hc hD
    refine ⟨∑ i, D * C * c ^ (-1 - α i), fun s => -v (T - s), ?_⟩
    filter_upwards [h₁.eventually hv, Ioc_mem_nhdsGT zero_lt_one] with s h hs
    have hd := (hasDerivAt_id' s).const_sub T
    refine ⟨?_, ∑ i, f (T - s) i, ?_, ?_⟩
    · simpa only [neg_smul, one_smul] using! h.1.scomp s hd
    · simpa only [neg_smul, one_smul, neg_neg] using! (h.2.1.scomp s hd).neg
    · simpa only [Real.rpow_zero, one_smul] using (acc_scale 0 0 hc hD hC hp hs h.2.2)
  rcases hm.alternative hβ with h | ⟨z, hz, K, hK⟩
  · exact .inl (by simpa only [Function.comp_def, sub_sub_cancel] using h.comp h₂)
  refine .inr ⟨z, ?_, Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩⟩
  · simpa only [Function.comp_def, sub_sub_cancel] using hz.comp h₂
  filter_upwards [h₂.eventually hK, self_mem_nhdsWithin] with t ht ht'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt ht')) _)]
  rwa [sub_sub_cancel] at ht

/-- Perspective change of variables. -/
lemma perspective {s : ℝ} (hs : 0 < s) {v : ℝ → E} {w : E}
    (hx : HasDerivAt x (v s⁻¹) s⁻¹) (hv : HasDerivAt v w s⁻¹) :
    HasDerivAt (fun s => s • x s⁻¹) (x s⁻¹ - s⁻¹ • v s⁻¹) s ∧
    HasDerivAt (fun s => x s⁻¹ - s⁻¹ • v s⁻¹) (s ^ (-3 : ℝ) • w) s := by
  have hi := hasDerivAt_inv hs.ne'
  have hx' := hx.scomp s hi
  constructor
  · have h := (hasDerivAt_id' s).smul hx'
    rw [smul_smul, one_smul, mul_neg, sq, mul_inv, mul_inv_cancel_left₀ hs.ne',
      neg_smul, add_comm, ← sub_eq_add_neg] at h
    exact h
  · have h := hx'.sub (hi.smul (hv.scomp s hi))
    rw [smul_smul, Function.comp_apply, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub,
      ← neg_smul, mul_neg, neg_neg] at h
    rw [Real.rpow_neg hs.le, Real.rpow_ofNat, pow_succ', mul_inv]
    exact h

/-- Either the norm grows superlinearly at infinity or the asymptotic mean
velocity exists, with rate. Here take `b` the *smallest* power. -/
public theorem IsMotion.infinite [FiniteDimensional ℝ E]
    (hx : IsMotion Q α x atTop) {b : ℝ} (hb : 0 < b) (hα : ∀ i, b ≤ α i) :
    Tendsto (fun t => ‖t⁻¹ • x t‖) atTop atTop ∨
    ∃ y : E, Tendsto (fun t => t⁻¹ • x t) atTop (𝓝 y) ∧
      (fun t => x t - t • y) =O[atTop] (fun t => t ^ (2 / (2 + b))) := by
  obtain ⟨hd, he⟩ := exponent hb
  let β := 1 - 2 / (2 + b)
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hd.2, sub_lt_self _ hd.1⟩
  have hp (i) : -1 - α i ≤ 0 ∧ β - 2 ≤ (β - 1) * (-1 - α i) + -3 := by
    constructor
    · exact sub_nonpos.mpr ((neg_nonpos.mpr zero_le_one).trans (hb.le.trans (hα i)))
    · dsimp [β]
      linarith only [he, mul_le_mul_of_nonneg_left (hα i) hd.1.le]
  have hm : Model Q β (fun s => s • x s⁻¹) := by
    obtain ⟨v, f, C, hC, hv⟩ := hx
    intro c D hc hD
    refine ⟨∑ i, D * C * c ^ (-1 - α i), fun s => x s⁻¹ - s⁻¹ • v s⁻¹, ?_⟩
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually hv, Ioc_mem_nhdsGT zero_lt_one]
      with s h hs
    obtain ⟨hx', hv'⟩ := perspective hs.1 h.1 h.2.1
    refine ⟨hx', _, hv', ?_⟩
    simpa only [Real.rpow_one] using acc_scale 1 (-3) hc hD hC hp hs h.2.2
  have ht : Tendsto (fun t => t⁻¹) atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_atTop_nhdsGT_zero
  rcases hm.alternative hβ with h | ⟨z, hz, K, hK⟩
  · exact .inl (by simpa only [Function.comp_def, inv_inv] using h.comp ht)
  refine .inr ⟨z, ?_, Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩⟩
  · simpa only [Function.comp_def, inv_inv] using hz.comp ht
  filter_upwards [ht.eventually hK, eventually_gt_atTop 0] with t h ht
  rw [inv_inv, Real.inv_rpow ht.le] at h
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg t)
  rw [← norm_smul, smul_sub, smul_inv_smul₀ ht.ne', Real.norm_of_nonneg ht.le,
    mul_left_comm t K] at h'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    show 2 / (2 + b) = 1 - β from (sub_sub_cancel _ _).symm, Real.rpow_sub ht,
    Real.rpow_one, div_eq_mul_inv]
  exact h'

end OAI.MathematicalPhysics.NewtonianGravity.Poly

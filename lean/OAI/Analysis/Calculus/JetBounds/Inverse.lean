module

public import OAI.Analysis.Calculus.JetBounds.Derivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth descent through charts

* Quantitative inverse function theorem in jet norm (Gevrey weights).
  Assumes qualitative (smooth) local inverse given; argument by continuity
  in the jet radius, using composition.
* Descent of smoothness & jet bounds through local diffeomorphisms.
* Transport of fields across parameterized charts with extension by zero.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

/-! ## Estimating a local inverse -/

private theorem fitting {K : ℝ} (hK : 2 ≤ K) :
    1 ≤ K ^ 6 ∧
    ∃ s, 0 < s ∧ s ≤ 1 ∧ 4 * K * K * s ≤ 1 ^ 2 ∧ 2 * K * (K ^ 6)⁻¹ ≤ s := by
  have h := one_le_two.trans hK
  have hp := zero_lt_one.trans_le h
  refine ⟨one_le_pow₀ h, (K ^ 4)⁻¹, by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h), ?_, ?_⟩
  · field_simp
    exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (by gcongr)
  · field_simp
    exact hK

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {σ r s A I ρ : ℝ}
variable {f : E → F} {x : E} {g : F → E} {y : F} {L : F →L[ℝ] E}

theorem continuous_jetSeminorm_radius : Continuous (fun r => jetSeminorm k σ r f x) := by
  simp_rw [jetSeminorm_eq_sum, jetWeight]
  fun_prop

/-- The nonlinear remainder scales at least quadratically. -/
theorem jetSeminorm_remainder (hf : ContDiffAt ℝ k f x) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    jetSeminorm k σ (a * r) (fun z => f z - fderiv ℝ f x z) x ≤ a ^ 2 * jetSeminorm k σ r f x := by
  rw [jetSeminorm_eq_sum, jetSeminorm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [jetWeight_mul ha, mul_assoc]
  have hf' : ContDiffAt ℝ ((i + 1 : ℕ) : ℕ∞ω) f x :=
    hf.of_le (Nat.cast_le.mpr (Finset.mem_range.mp hi))
  have hn := jetWeight_nonneg (i + 1) σ r
  cases i with
  | zero =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      fderiv_fun_sub (hf'.differentiableAt (by simp)) (fderiv ℝ f x).differentiableAt,
      ContinuousLinearMap.fderiv, sub_self, norm_zero, mul_zero, mul_zero]
    positivity
  | succ i =>
    have hlin (M : E →L[ℝ] F) : iteratedFDeriv ℝ (i.succ + 1) M x = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ M = fun _ => M by funext; exact M.fderiv,
        iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    rw [fun_iteratedFDeriv_sub_apply hf' (fderiv ℝ f x).contDiff.contDiffAt, hlin, sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha' (by omega)) (by positivity)

/-- Quantitative inverse function estimate: `g` is a known smooth local right inverse,
`L` is a left inverse for the differential of `f`. -/
theorem jetSeminorm_rightInverse (hf : ContDiffAt ℝ k f (g y)) (hg : ContDiffAt ℝ k g y)
    (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z) (hf' : jetSeminorm k σ r f (g y) ≤ A)
    (hL : Function.LeftInverse L (fderiv ℝ f (g y))) (hLI : ‖L‖ ≤ I)
    (hs : 0 < s) (hsr : s ≤ r) (hsmall : 4 * I * A * s ≤ r ^ 2) (hρ : 2 * I * ρ ≤ s) :
    jetSeminorm k σ ρ g y ≤ s := by
  have hI := (norm_nonneg _).trans hLI
  have hr := hs.trans_le hsr
  rcases le_total ρ 0 with h | h
  · exact (jetSeminorm_mono le_rfl le_rfl h).trans (by rw [jetSeminorm_radius_zero]; exact hs.le)
  -- If the result fails, take a smaller radius giving equality.
  by_contra! hbad
  have hc : Continuous (fun t => jetSeminorm k σ t g y) := continuous_jetSeminorm_radius
  obtain ⟨t, ⟨ht, ht'⟩, heq⟩ := intermediate_value_Icc h hc.continuousOn
    (show s ∈ Icc (jetSeminorm k σ 0 g y) _ from ⟨by simpa using hs.le, hbad.le⟩)
  change jetSeminorm k σ t g y = s at heq
  -- Use the formula linearized at g y.
  let R := fun x => f x - fderiv ℝ f (g y) x
  have hR : ContDiffAt ℝ k R (g y) := hf.sub (fderiv ℝ f (g y)).contDiff.contDiffAt
  have hrew : g =ᶠ[𝓝 y] fun z => L (z - R (g z)) := by
    filter_upwards [hfg] with z hz
    simp [R, hz, hL _]
  have hrem : jetSeminorm k σ t (fun z => R (g z)) y ≤ (s / r) ^ 2 * A := by
    apply (jetSeminorm_comp hR hg).trans
    rw [heq]
    have hrem := jetSeminorm_remainder (σ := σ) (r := r) hf
      (div_nonneg hs.le hr.le) ((div_le_one hr).mpr hsr)
    rw [div_mul_cancel₀ _ hr.ne'] at hrem
    exact hrem.trans (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
  have hbound : s ≤ I * (ρ + (s / r) ^ 2 * A) := by
    refine heq.ge.trans ?_
    rw [jetSeminorm_congr hrew]
    have hrg := hR.comp y hg
    apply (jetSeminorm_map L (contDiffAt_id.sub hrg)).trans
    refine mul_le_mul hLI ((jetSeminorm_sub contDiffAt_id hrg).trans
      (add_le_add ?_ hrem)) jetSeminorm_nonneg hI
    exact jetSeminorm_id.trans (max_le h ht')
  have hquad : I * ((s / r) ^ 2 * A) ≤ s / 4 := by
    field_simp
    linear_combination hsmall
  rw [mul_add] at hbound
  linarith only [hbound, hρ, hquad, hs]

theorem JetBoundAt.rightInverse (hf : JetBoundAt k σ r f (g y) A) (hg : ContDiffAt ℝ k g y)
    (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z)
    (hL : Function.LeftInverse L (_root_.fderiv ℝ f (g y))) (hLI : ‖L‖ ≤ I)
    (hs : 0 < s) (hsr : s ≤ r) (hsmall : 4 * I * A * s ≤ r ^ 2) (hρ : 2 * I * ρ ≤ s) :
    JetBoundAt k σ ρ g y (‖g y‖ + s) := by
  refine ⟨hg, jetNorm_eq.le.trans (add_le_add le_rfl ?_)⟩
  exact jetSeminorm_rightInverse hf.smooth hg hfg hf.hle hL hLI hs hsr hsmall hρ

variable {K : ℝ}

/-- Variant with a single parameter and unit radii. -/
theorem jetSeminorm_rightInverse_unit (hf : ContDiffAt ℝ k f (g y)) (hg : ContDiffAt ℝ k g y)
    (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z) (hf' : jetSeminorm k σ 1 f (g y) ≤ K)
    (hL : Function.LeftInverse L (fderiv ℝ f (g y))) (hLK : ‖L‖ ≤ K) (hK : 2 ≤ K) :
    jetSeminorm k σ 1 g y ≤ K ^ (6 * k) := by
  obtain ⟨h, s, hs₀, hs, ha, hb⟩ := fitting hK
  have hp := zero_lt_one.trans_le h
  have bound := (jetSeminorm_rightInverse hf hg hfg hf' hL hLK hs₀ hs ha hb).trans hs
  rw [← mul_inv_cancel₀ hp.ne', pow_mul]
  exact (jetSeminorm_scale h).trans (mul_le_of_le_one_right (by positivity) bound)

theorem JetBoundAt.rightInverse_unit (hf : JetBoundAt k σ 1 f (g y) K) (hg : ContDiffAt ℝ k g y)
    (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z)
    (hL : Function.LeftInverse L (_root_.fderiv ℝ f (g y))) (hLK : ‖L‖ ≤ K) (hK : 2 ≤ K) :
    JetBoundAt k σ 1 g y (‖g y‖ + K ^ (6 * k)) := by
  refine ⟨hg, jetNorm_eq.le.trans (add_le_add le_rfl ?_)⟩
  exact jetSeminorm_rightInverse_unit hf.smooth hg hfg hf.hle hL hLK hK

end

/-! ## Descent using the inverse function theorem -/

open Function

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : WithTop ℕ∞} {f : E → F} {g : F → G} {x : E}

section

variable [CompleteSpace E]

private theorem section_at (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x)
    (hd : (fderiv ℝ f x).IsInvertible) :
    ∃ i : F → E, i (f x) = x ∧ ContDiffAt ℝ n i (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (i y) = y := by
  obtain ⟨L, hL⟩ := hd
  have D : HasFDerivAt f (L : E →L[ℝ] F) x := hL.symm ▸ (hf.differentiableAt hn).hasFDerivAt
  exact ⟨_, hf.localInverse_apply_image D hn, hf.to_localInverse D hn,
    (hf.hasStrictFDerivAt' D hn).eventually_right_inverse⟩

theorem contDiffAt_left_of_comp (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x)
    (hd : (fderiv ℝ f x).IsInvertible) (hg : ContDiffAt ℝ n (g ∘ f) x) :
    ContDiffAt ℝ n g (f x) := by
  obtain ⟨i, e, hi, eq⟩ := section_at hn hf hd
  have hk : ContDiffAt ℝ n (g ∘ f) (i (f x)) := by rw [e]; exact hg
  exact (hk.comp _ hi).congr_of_eventuallyEq (eq.mono fun _ h => congrArg g h.symm)

/-- Descent through a chart, losing radius but no amplitude for the descending jet.
The two smallness conditions are those for the inverse jet to fit in radius `s`. -/
theorem JetBoundAt.left_shrink {k j : ℕ} {σ r s ρ A B I : ℝ}
    (hj : j ≠ 0) (hk : k ≤ j)
    (hf : JetBoundAt j σ r f x A) (hd : (_root_.fderiv ℝ f x).IsInvertible)
    (hn : ‖(_root_.fderiv ℝ f x).inverse‖ ≤ I)
    (hs : 0 < s) (hsr : s ≤ r) (hsmall : 4 * I * A * s ≤ r ^ 2) (hρ : 2 * I * ρ ≤ s)
    (hg : JetBoundAt k σ s (g ∘ f) x B) :
    JetBoundAt k σ ρ g (f x) B := by
  obtain ⟨i, e, hi, eq⟩ := section_at (by simp [hj]) hf.smooth hd
  replace hi := hi.of_le (Nat.cast_le.mpr hk)
  replace hf := hf.order hk
  have h : jetSeminorm k σ ρ i (f x) ≤ s := by
    refine jetSeminorm_rightInverse ?_ hi eq ?_ ?_ hn hs hsr hsmall hρ
    · rw [e]; exact hf.smooth
    · rw [e]; exact hf.hle
    · rw [e]; exact fun _ => hd.inverse_apply_eq.mpr rfl
  have hg' : JetBoundAt k σ s (g ∘ f) (i (f x)) B := by rw [e]; exact hg
  exact (hg'.comp' hi h).congr (eq.mono fun _ hy => congrArg g hy.symm)

/-- Polynomial-cost variant (only intended for fixed-order bounds). -/
theorem JetBoundAt.left_of_comp {k : ℕ} {σ K A : ℝ} (hk : k ≠ 0)
    (hf : JetBoundAt k σ 1 f x K) (hd : (_root_.fderiv ℝ f x).IsInvertible)
    (hn : ‖(_root_.fderiv ℝ f x).inverse‖ ≤ K) (hK : 2 ≤ K)
    (hg : JetBoundAt k σ 1 (g ∘ f) x A) :
    JetBoundAt k σ 1 g (f x) (K ^ (6 * k) * A) := by
  obtain ⟨h, s, hs₀, hs, ha, hb⟩ := fitting hK
  rw [← mul_inv_cancel₀ (zero_lt_one.trans_le h).ne', pow_mul]
  exact (JetBoundAt.left_shrink hk le_rfl hf hd hn hs₀ hs ha hb (hg.shrink hs)).scale h

/-! ## Pushing fields along charts -/

/-- Push an auxiliary field `v` along a chart. It must be constant on the
fibres, with (pushforward) support inside a closed subset `K` of the image. -/
theorem contDiff_restrict_extend {s : Set E} (hs : IsOpen s)
    (hn : n ≠ 0) (hf : ContDiffOn ℝ n f s)
    (hd : ∀ x ∈ s, (fderiv ℝ f x).IsInvertible)
    {v : E → G} (hv : ContDiffOn ℝ n v s)
    (hfibre : ∀ x ∈ s, ∀ y ∈ s, f x = f y → v x = v y)
    {K : Set F} (hK : IsClosed K) (hKs : K ⊆ f '' s)
    (hsupp : ∀ x ∈ s, v x ≠ 0 → f x ∈ K) :
    let g := extend (s.domRestrict f) (s.domRestrict v) 0
    ContDiff ℝ n g ∧ EqOn (g ∘ f) v s ∧ tsupport g ⊆ K := by
  intro g
  have factors : FactorsThrough (s.domRestrict v) (s.domRestrict f) :=
    fun x y => hfibre _ x.2 _ y.2
  have eq : EqOn (g ∘ f) v s := fun x hx => factors.extend_apply _ ⟨x, hx⟩
  have zero (y : F) (hy : y ∉ K) : g y = 0 := by
    by_cases h : y ∈ f '' s
    · obtain ⟨x, hx, rfl⟩ := h
      exact (eq hx).trans (by_contra fun h => hy (hsupp x hx h))
    · exact extend_apply' _ _ _ (fun ⟨x, he⟩ => h ⟨x, x.2, he⟩)
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, eq, closure_minimal
    (fun y hy => by_contra fun h => hy (zero y h)) hK⟩
  by_cases h : y ∈ K
  · obtain ⟨x, hx, rfl⟩ := hKs h
    exact contDiffAt_left_of_comp hn (hf.contDiffAt (hs.mem_nhds hx)) (hd x hx)
      ((hv.congr eq).contDiffAt (hs.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (mem_of_superset (hK.isOpen_compl.mem_nhds h) zero)

end

section

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Injectivity for chart with parameters. -/
theorem injective_fderivWithin_fiber {p : X → Y → Z} {a : X} {b : Y} {s : Set (X × Y)}
    (hu : UniqueDiffWithinAt 𝕜 s (a, b))
    (h : DifferentiableWithinAt 𝕜 (uncurry p) s (a, b))
    (hs : ∀ᶠ y in 𝓝 b, (a, y) ∈ s)
    (hi : Injective (fderiv 𝕜 (p a) b)) :
    Injective (fderivWithin 𝕜 (fun z => (z.1, uncurry p z)) s (a, b)) := by
  have hd := h.hasFDerivWithinAt
  -- Vary just the second component: this derivative is injective.
  have hb := (hd.comp b (hasFDerivAt_prodMk_right _ _).hasFDerivWithinAt
    (show MapsTo _ {y | (a, y) ∈ s} s from fun _ hy => hy)).hasFDerivAt hs
  change HasFDerivAt (p a) _ _ at hb
  rw [injective_iff_map_eq_zero _, hb.fderiv] at hi
  rw [injective_iff_map_eq_zero _, (hasFDerivWithinAt_fst.prodMk hd).fderivWithin hu]
  rintro ⟨u, v⟩ e
  obtain rfl : u = 0 := congrArg Prod.fst e
  exact Prod.ext rfl (hi v (congrArg Prod.snd e))

theorem clm_isInvertible [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X] {L : X →L[𝕜] X}
    (h : Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap h).toContinuousLinearEquiv, rfl⟩

end

/-- Closed target for extension with parameters. -/
private theorem closed_image {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K)
    {f : P → X → X} (hf : ContinuousOn (uncurry f) (univ ×ˢ K)) :
    IsClosed {p : P × X | p.2 ∈ f p.1 '' K} := by
  have := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun p : (P × X) × K => f p.1.1 p.2) :=
    hf.comp_continuous (continuous_fst.fst.prodMk continuous_snd.subtype_val)
      fun _ => ⟨trivial, Subtype.prop _⟩
  convert isClosedMap_fst_of_compactSpace _ (isClosed_eq hc continuous_fst.snd) using 1
  ext p
  constructor
  · rintro ⟨x, hx, eq⟩
    exact ⟨(p, ⟨x, hx⟩), eq, rfl⟩
  · rintro ⟨⟨q, x⟩, h, rfl⟩
    exact ⟨x, x.2, h⟩

/-- Charts with parameters; each point carrying a nonzero value
has some preimage in a fixed compact set. -/
theorem exists_contDiff_extend_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : Set F} (hs : IsOpen s) (hn : n ≠ 0)
    {f : E → F → F} (hf : ContDiffOn ℝ n (uncurry f) (univ ×ˢ s))
    (hd : ∀ p, ∀ x ∈ s, Injective (fderiv ℝ (f p) x))
    {v : E → F → G} (hv : ContDiffOn ℝ n (uncurry v) (univ ×ˢ s))
    (hfibre : ∀ p, ∀ x ∈ s, ∀ y ∈ s, f p x = f p y → v p x = v p y)
    {K : Set F} (hK : IsCompact K) (hKs : K ⊆ s)
    (hsupp : ∀ p, ∀ x ∈ s, v p x ≠ 0 → f p x ∈ f p '' K) :
    ∃ g : E → F → G, ContDiff ℝ n (uncurry g) ∧
      (∀ p, ∀ x ∈ s, g p (f p x) = v p x) ∧
      tsupport (uncurry g) ⊆ {y | y.2 ∈ f y.1 '' K} := by
  have o : IsOpen ((univ : Set E) ×ˢ s) := isOpen_univ.prod hs
  suffices ∃ g : E × F → G, ContDiff ℝ n g ∧
      EqOn (g ∘ fun x => (x.1, uncurry f x)) (uncurry v) (univ ×ˢ s) ∧
      tsupport g ⊆ {y | y.2 ∈ f y.1 '' K} by
    obtain ⟨g, hg, hv, hk⟩ := this
    exact ⟨curry g, hg, fun p x hx => hv (x := (p, x)) ⟨trivial, hx⟩, hk⟩
  refine ⟨_, contDiff_restrict_extend o hn (contDiffOn_fst.prodMk hf) ?_ hv ?_
    (closed_image hK (hf.continuousOn.mono (prod_mono_right hKs))) ?_
    (fun _ hz => hsupp _ _ hz.2)⟩
  · rintro ⟨p, x⟩ hx
    rw [← fderivWithin_of_isOpen o hx]
    exact clm_isInvertible (injective_fderivWithin_fiber (o.uniqueDiffOn _ hx)
      (hf.differentiableOn hn _ hx)
      (mem_of_superset (hs.mem_nhds hx.2) fun _ h => ⟨trivial, h⟩) (hd _ _ hx.2))
  · rintro ⟨p, x⟩ hx ⟨p', x'⟩ hx' h
    obtain rfl : p = p' := congrArg Prod.fst h
    exact hfibre _ _ hx.2 _ hx'.2 (congrArg Prod.snd h)
  · rintro y ⟨x, hx, eq⟩
    exact ⟨(y.1, x), ⟨trivial, hKs hx⟩, Prod.ext rfl eq⟩

end JetBounds

end

end OAI.Analysis.Calculus

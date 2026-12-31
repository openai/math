module

public import OAI.Analysis.ODE.CompleteFlow.Definition
public import OAI.Analysis.Calculus.JointSpatial.TimeDependence
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Flows on Banach spaces

For a jointly continuous velocity, C¹ in space with jointly continuous spatial
derivative, we show the basic flow properties assuming completeness (`CompleteVelocity`):

* uniqueness and identification of trajectories,
* composition rule,
* joint continuity.

In finite dimensions completeness is established under a linear growth hypothesis, by
Picard-Lindelöf and Gronwall.

## Gronwall and barriers

We often use the integral form of Gronwall, both forwards and backwards in
time. For unsigned integrals we use the set integral on `uIoc a b`.

* `gronwall_clock`: abstract clock form
* `gronwall_of_integral`: integral form
* `bootstrap_uIcc`: continuity method
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.NormEstimates

namespace OAI.Analysis.ODE

@[expose] public section

namespace CompleteFlow

open Set Filter _root_.MeasureTheory
open scoped Interval Topology FastNormed

section Induction

variable {T : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T]
  [TopologicalSpace T] [OrderTopology T] {a b : T} {P : T → Prop}

private lemma uIcc_induction_of_le (hab : a ≤ b)
    (hc : IsClosed (uIcc a b ∩ {t | P t})) (h0 : P a)
    (step : ∀ t ∈ uIcc a b, t ≠ b → (∀ s ∈ uIcc a t, P s) →
      ∀ᶠ s in 𝓝[uIcc t b] t, P s) :
    ∀ t ∈ uIcc a b, P t := by
  rw [uIcc_of_le hab] at hc step ⊢
  rw [inter_comm] at hc
  apply subset_def.mp
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
  intro t ht ht'
  replace ht' : uIcc a t ⊆ {s | P s} := (uIcc_of_le ht.1).symm ▸ ht'
  have h :=
      step t (Ico_subset_Icc_self ht) ht.2.ne (subset_def.mp ht')
  rw [uIcc_of_le ht.2.le] at h
  exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT ht.2) h

set_option backward.isDefEq.respectTransparency false in
lemma uIcc_induction
    (hc : IsClosed (uIcc a b ∩ {t | P t})) (h0 : P a)
    (step : ∀ t ∈ uIcc a b, t ≠ b → (∀ s ∈ uIcc a t, P s) →
      ∀ᶠ s in 𝓝[uIcc t b] t, P s) :
    ∀ t ∈ uIcc a b, P t := by
  rcases le_total a b with hab | hab
  · exact uIcc_induction_of_le hab hc h0 step
  · have h (x y : T) : (uIcc (α := Tᵒᵈ) x y : Set T) = uIcc x y := by
      ext
      exact and_comm
    rw [← h]
    apply uIcc_induction_of_le (T := Tᵒᵈ) (a := a) (b := b) (P := P) hab _ h0
    · simp only [h]
      exact step
    · rw [h]
      exact hc

end Induction

variable {a b : ℝ} {y C : ℝ → ℝ} {A : ℝ}

lemma eventually_uIcc {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[uIcc a b] a, P t) :
    ∀ᶠ t in 𝓝[uIcc a b] a, ∀ s ∈ uIcc a t, P s := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hl hu)]
    with t ht hlt s hs
  exact hsub (ordConnected_Ioo.uIcc_subset ⟨hl, hu⟩ hlt hs) (uIcc_subset_uIcc_left ht hs)

private lemma isClosed_leOn (hy : ContinuousOn y (uIcc a b))
    (hc : ContinuousOn C (uIcc a b)) :
    IsClosed (uIcc a b ∩ {t | y t ≤ C t}) :=
  (hy.prodMk hc).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le continuous_fst continuous_snd)

/-- Continuity method. -/
lemma bootstrap_uIcc (hy : ContinuousOn y (uIcc a b)) (ha : y a ≤ A)
    (step : ∀ t ∈ uIcc a b, (∀ s ∈ uIcc a t, y s ≤ A) → y t < A) :
    ∀ t ∈ uIcc a b, y t < A := by
  have h : ∀ t ∈ uIcc a b, y t ≤ A := by
    apply uIcc_induction (isClosed_leOn hy continuousOn_const) ha
    intro t ht _ hw
    exact ((hy t ht).mono (uIcc_subset_uIcc_right ht)).tendsto.eventually
      (ge_mem_nhds (step _ ht hw))
  exact fun t ht => step t ht (fun s hs => h s (uIcc_subset_uIcc_left ht hs))

/-- Gronwall with respect to a general continuous clock `C`. Rather than
a differential inequality, the hypothesis bounds the growth of `y`
by (a bound on `y`) times the elapsed clock. -/
theorem gronwall_clock (hy : ContinuousOn y (uIcc a b)) (hc : ContinuousOn C (uIcc a b))
    (hA : 0 ≤ A) (ha : y a ≤ A)
    (step : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t, ∀ M : ℝ, 0 ≤ M →
      (∀ r ∈ uIcc s t, y r ≤ M) → y t ≤ y s + (C t - C s) * M) :
    y b ≤ A * Real.exp (C b - C a) := by
  let g (ε t : ℝ) := (A + ε) * Real.exp ((1 + ε) * (C t - C a))
  have hL : Tendsto (fun ε => g ε b) (𝓝[>] 0) (𝓝 (g 0 b)) :=
    (show Continuous (fun ε => g ε b) by unfold g; fun_prop).continuousWithinAt
  suffices ∀ᶠ ε in 𝓝[>] 0, y b ≤ g ε b by simpa [g] using ge_of_tendsto hL this
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hg : ContinuousOn (g ε) (uIcc a b) := by unfold g; fun_prop
  have ha' : y a ≤ g ε a := by simpa [g] using ha.trans (le_add_of_nonneg_right he.le)
  refine uIcc_induction (isClosed_leOn hy hg) ha' ?_ b right_mem_uIcc
  intro s hs _ hb
  let M := (1 + ε) * g ε s
  have hp : 0 < g ε s := by unfold g; positivity
  have hlt : y s < M := (hb s right_mem_uIcc).trans_lt (lt_mul_of_one_lt_left hp (by simpa))
  have hevent : ∀ᶠ r in 𝓝[uIcc s b] s, y r ≤ M :=
    ((hy s hs).mono (uIcc_subset_uIcc_right hs)).tendsto.eventually (ge_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin, eventually_uIcc hevent] with t ht het
  have hst : s ∈ uIcc a t := by
    clear * - hs ht
    grind [mem_uIcc]
  calc
    y t ≤ y s + (C t - C s) * M :=
      step t (uIcc_subset_uIcc_right hs ht) s hst M (by unfold M; positivity) het
    _ ≤ g ε s + (C t - C s) * M := by gcongr; exact hb _ right_mem_uIcc
    _ = g ε s * ((1 + ε) * (C t - C s) + 1) := by unfold M; ring
    _ ≤ g ε s * Real.exp ((1 + ε) * (C t - C s)) := by gcongr; apply Real.add_one_le_exp
    _ = g ε t := by
      unfold g
      rw [mul_assoc, ← Real.exp_add, ← mul_add, add_comm (C s - _), sub_add_sub_cancel]

section Unsigned
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

lemma continuousOn_integral_uIoc (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun t => ∫ r in uIoc a t, f r) (uIcc a b) := by
  have hc := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc a b) volume from
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (intervalIntegrable_iff.mp hf))
  rcases le_total a b with hab | hab
  · refine hc.congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [intervalIntegral.integral_of_le ht.1, uIoc_of_le ht.1]
  · refine hc.neg.congr fun t ht => ?_
    rw [uIcc_of_ge hab] at ht
    simp only [Pi.neg_apply, intervalIntegral.integral_of_ge ht.2, uIoc_of_ge ht.2, neg_neg]

lemma integral_uIoc_add (hf : IntervalIntegrable f volume a b)
    {t} (ht : t ∈ uIcc a b) :
    (∫ r in uIoc a t, f r) + (∫ r in uIoc t b, f r) = (∫ r in uIoc a b, f r) := by
  have h₁ := hf.mono_set (uIcc_subset_uIcc_left ht)
  have h₂ := hf.mono_set (uIcc_subset_uIcc_right ht)
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at ht
    simp only [uIoc_of_le, ht.1, ht.2, hab]
    simpa only [intervalIntegral.integral_of_le, ht.1, ht.2, hab] using
      intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  · rw [uIcc_of_ge hab] at ht
    rw [add_comm]
    simp only [uIoc_of_ge, ht.1, ht.2, hab]
    simpa only [intervalIntegral.integral_of_le, ht.1, ht.2, hab] using
      intervalIntegral.integral_add_adjacent_intervals h₂.symm h₁.symm
end Unsigned

lemma integral_uIoc_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ uIcc a b, f t ≤ g t) :
    (∫ t in uIoc a b, f t) ≤ ∫ t in uIoc a b, g t :=
  setIntegral_mono_on (intervalIntegrable_iff.mp hf) (intervalIntegrable_iff.mp hg)
    measurableSet_Ioc (fun _ ht => h _ (Ioc_subset_Icc_self ht))

lemma integral_uIoc_nonneg {f : ℝ → ℝ} (h : ∀ t ∈ uIcc a b, 0 ≤ f t) :
    0 ≤ ∫ t in uIoc a b, f t :=
  setIntegral_nonneg measurableSet_Ioc (fun _ ht => h _ (Ioc_subset_Icc_self ht))

lemma integral_uIoc_mono_right {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ uIcc a b, 0 ≤ f t) {t} (ht : t ∈ uIcc a b) :
    (∫ r in uIoc a t, f r) ≤ ∫ r in uIoc a b, f r := by
  rw [← integral_uIoc_add hf ht]
  exact le_add_of_nonneg_right (integral_uIoc_nonneg
    (fun _ hr => h _ (uIcc_subset_uIcc_right ht hr)))

theorem gronwall_of_integral {c g : ℝ → ℝ}
    (hc : IntervalIntegrable c volume a b) (hg : IntervalIntegrable g volume a b)
    (hc0 : ∀ r ∈ uIcc a b, 0 ≤ c r) (hA : 0 ≤ A)
    (hg' : ∀ r ∈ uIcc a b, g r ≤ c r * y r)
    (hy : ∀ t ∈ uIcc a b, y t ≤ A + ∫ r in uIoc a t, g r) :
    y b ≤ A * Real.exp (∫ r in uIoc a b, c r) := by
  refine (hy b right_mem_uIcc).trans ?_
  rw [← sub_zero (∫ r in uIoc a b, c r),
    show (0 : ℝ) = ∫ r in uIoc a a, c r by simp]
  apply gronwall_clock (y := fun t => A + ∫ r in uIoc a t, g r)
    (continuousOn_const.add (continuousOn_integral_uIoc hg))
    (continuousOn_integral_uIoc hc) hA (by simp)
  intro t ht s hs M _ hm
  have hsub := uIcc_subset_uIcc_left ht
  have hst := (uIcc_subset_uIcc_right hs).trans hsub
  rw [← integral_uIoc_add (hc.mono_set hsub) hs, add_sub_cancel_left,
    ← integral_uIoc_add (hg.mono_set hsub) hs, ← add_assoc, ← integral_mul_const]
  gcongr 1
  refine integral_uIoc_mono (hg.mono_set hst) ((hc.mono_set hst).mul_const M) ?_
  intro r hr
  exact (hg' _ (hst hr)).trans (mul_le_mul_of_nonneg_left
    ((hy _ (hst hr)).trans (hm _ hr)) (hc0 _ (hst hr)))

lemma integral_uIoc_const (s t c : ℝ) :
    (∫ _ in uIoc s t, c) = |t - s| * c := by
  rw [setIntegral_const, measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

section Differential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma integral_deriv_uIcc {f f' : ℝ → E} {I : Set ℝ}
    (hd : ∀ r ∈ I, HasDerivWithinAt f (f' r) I r)
    (hi : IntervalIntegrable f' volume a b) (hs : uIcc a b ⊆ I) :
    (∫ r in a..b, f' r) = f b - f a := by
  exact (sub_eq_iff_eq_add'.mpr (HasDerivR.eq_add (hasDerivR_of_deriv hd) hs hi)).symm

variable {f f' : ℝ → E} {c : ℝ}

theorem gronwall_norm_shift
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt f (f' r) (uIcc a b) r)
    (hi : IntervalIntegrable f' volume a b)
    {T : ℝ} (hT : |b - a| ≤ T) (hc : 0 ≤ c) {d : ℝ} (hd0 : 0 ≤ d)
    (hle : ∀ t ∈ uIcc a b, ‖f' t‖ ≤ c * (d + ‖f t‖)) :
    ‖f b‖ ≤ (d + ‖f a‖) * Real.exp (T * c) := by
  have h : Real.exp (∫ _ in uIoc a b, c) ≤ Real.exp (T * c) := by
    rw [integral_uIoc_const]
    gcongr
  refine (le_add_of_nonneg_left hd0).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h (by positivity)))
  apply gronwall_of_integral (y := fun r => d + ‖f r‖)
    intervalIntegrable_const hi.norm (fun _ _ => hc) (by positivity) hle
  intro t ht
  have hs := uIcc_subset_uIcc_left ht
  rw [add_assoc, HasDerivR.eq_add (hasDerivR_of_deriv hd) hs (hi.mono_set hs)]
  gcongr 1
  exact (norm_add_le ..).trans
    (add_le_add le_rfl intervalIntegral.norm_integral_le_integral_norm_uIoc)

theorem gronwall_deriv_norm
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt f (f' r) (uIcc a b) r)
    (hi : IntervalIntegrable f' volume a b) (hc : 0 ≤ c)
    (hle : ∀ t ∈ uIcc a b, ‖f' t‖ ≤ c * ‖f t‖) :
    ‖f b‖ ≤ ‖f a‖ * Real.exp (|b - a| * c) := by
  simpa only [zero_add] using gronwall_norm_shift hd hi le_rfl hc le_rfl
    (by simpa only [zero_add])

end Differential

end CompleteFlow

/-! ## Uniqueness and continuous dependence -/

namespace CompleteFlow

open Set Filter Metric _root_.MeasureTheory
open scoped Topology Interval ContDiff NNReal FastNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {v : ℝ → E → E} {γ η : ℝ → E} {s t : ℝ} {x : E} {k : ℕ∞ω}

lemma eventually_uniformWithin {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {K : Set B} (hK : IsCompact K) {x : A} {P : A → B → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝[S ×ˢ K] (x, y), P p.1 p.2) :
    ∀ᶠ x' in 𝓝[S] x, ∀ y ∈ K, P x' y := by
  have := hK.eventually_forall_of_forall_eventually
    (P := fun a b => (a, b) ∈ S ×ˢ K → P a b) (x₀ := x)
    (fun y hy => eventually_nhdsWithin_iff.mp (h y hy))
  filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with a ha he b hb
  exact he b hb ⟨ha, hb⟩

/-- Uniform spatial linearization estimate along a compact curve, with an approximate
continuous derivative. -/
lemma SpatialContDiffOn.linearization (hv : SpatialContDiffOn 1 v (I ×ˢ univ)) (hI : IsCompact I)
    (hγ : ContinuousOn γ I) {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A I)
    {C : ℝ} (h : ∀ t ∈ I, ‖_root_.fderiv ℝ (v t) (γ t) - A t‖ < C) :
    ∃ R > 0, ∀ t ∈ I, ∀ y, ‖y - γ t‖ ≤ R →
      ‖v t y - v t (γ t) - A t (y - γ t)‖ ≤ C * ‖y - γ t‖ := by
  let f (x : E) t := _root_.fderiv ℝ (v t) (x + γ t) - A t
  have hc : ContinuousOn (Function.uncurry f) (univ ×ˢ I) :=
    ((hv.continuousOn_fderiv le_rfl).comp (continuousOn_snd.prodMk
      (continuousOn_fst.add (hγ.comp continuousOn_snd fun _ hp => hp.2)))
      (fun _ hp => ⟨hp.2, trivial⟩)).sub (hA.comp continuousOn_snd fun _ hp => hp.2)
  have : ∀ᶠ x in 𝓝[univ] 0, ∀ t ∈ I, ‖f x t‖ ≤ C :=
    eventually_uniformWithin hI fun t ht =>
      (hc.norm (0, t) ⟨trivial, ht⟩).tendsto.eventually
        (ge_mem_nhds (by simpa [f] using h t ht))
  rw [nhdsWithin_univ] at this
  obtain ⟨R, hR, he⟩ := nhds_basis_closedBall.eventually_iff.mp this
  refine ⟨R, hR, fun t ht y hy => ?_⟩
  refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ _ => hv.diff le_rfl ⟨ht, trivial⟩) (fun z hz => ?_)
    (mem_closedBall_self hR.le) (by simpa [dist_eq_norm])
  simpa [f] using he (x := z - γ t) (by simpa [dist_eq_norm] using hz) t ht

omit [NormedSpace ℝ E] in
lemma velocity_cont {F : Type*} [TopologicalSpace F] {v : ℝ → E → F}
    (hv : ContinuousOn (Function.uncurry v) (I ×ˢ univ))
    (hγ : ContinuousOn γ I) : ContinuousOn (fun r => v r (γ r)) I :=
  hv.comp (continuousOn_id.prodMk hγ) (fun _ hr => ⟨hr, mem_univ _⟩)

private theorem exists_lip [CompleteSpace E] (hγ : IsIntegralCurveOn γ v I)
    (hv : SpatialContDiffOn 1 v (I ×ˢ univ)) (hI : IsCompact I) :
    ∃ M > 0, ∃ R > 0, ∀ ⦃s t⦄, uIcc s t ⊆ I →
      ∀ η, IsIntegralCurveOn η v (uIcc s t) → ‖η s - γ s‖ < R →
        ‖η t - γ t‖ ≤ ‖η s - γ s‖ * M := by
  obtain ⟨D, hD⟩ := hI.exists_bound_of_continuousOn
    (velocity_cont (v := fun r => fderiv ℝ (v r)) (hv.continuousOn_fderiv le_rfl) hγ.continuousOn)
  obtain ⟨C, hC'⟩ := exists_gt (max 0 D)
  obtain ⟨hC, hCD⟩ := max_lt_iff.mp hC'
  obtain ⟨R, hR, hl⟩ := SpatialContDiffOn.linearization hv hI hγ.continuousOn
    (continuousOn_const (c := 0)) (fun t ht => by simpa using (hD t ht).trans_lt hCD)
  simp only [zero_apply, sub_zero] at hl
  let M := Real.exp (diam I * C)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨M, hM, R/M, div_pos hR hM, ?_⟩
  intro s t h η hη hs
  have hM1 : 1 ≤ M := Real.one_le_exp (mul_nonneg diam_nonneg hC.le)
  have hsmall := (lt_div_iff₀ hM).mp hs
  have hγ' := hγ.mono h
  have hc := hv.continuousOn.mono (prod_mono h Subset.rfl)
  let f' r := v r (η r) - v r (γ r)
  have hi : IntervalIntegrable f' volume s t :=
    ((velocity_cont hc hη.continuousOn).sub (velocity_cont hc hγ'.continuousOn)).intervalIntegrable
  have step r (hr : r ∈ uIcc s t) (hb : ∀ u ∈ uIcc s r, ‖η u - γ u‖ ≤ R) :
      ‖η r - γ r‖ ≤ ‖η s - γ s‖ * M := by
    have sub := uIcc_subset_uIcc_left hr
    simpa only [zero_add] using gronwall_norm_shift
      (fun u hu => (hη.mono sub u hu).fun_sub (hγ'.mono sub u hu))
      (hi.mono_set sub) (dist_le_diam_of_mem hI.isBounded (h hr) (h left_mem_uIcc))
      hC.le le_rfl
      (fun u hu => by
        rw [zero_add]
        exact hl _ (h (sub hu)) _ (hb u hu))
  exact step _ right_mem_uIcc (fun _ hr => (bootstrap_uIcc
    (hη.continuousOn.sub hγ'.continuousOn).norm
    ((le_mul_of_one_le_right (norm_nonneg _) hM1).trans hsmall.le)
    (fun r hr hb => (step r hr hb).trans_lt hsmall) _ hr).le)

namespace CompleteVelocity

lemma of_exists (h1 : 1 ≤ k) (hk : k ≤ ∞) (hI : I.OrdConnected)
    (hc : SpatialContDiffOn k v (I ×ˢ univ))
    (he : ∀ s ∈ I, ∀ x, ∃ y, IsIntegralCurveOn y v I ∧ y s = x) :
    CompleteVelocity k v I := by
  refine ⟨h1, hk, hI, hc, fun s _ hs ht x => ?_⟩
  obtain ⟨y, hy, h⟩ := he s hs x
  exact ⟨y, hy.mono (hI.uIcc_subset hs ht), h⟩

lemma mono (hv : CompleteVelocity k v I) {J : Set ℝ} (hJ : J.OrdConnected) (h : J ⊆ I) :
    CompleteVelocity k v J :=
  ⟨hv.one, hv.order, hJ, hv.cx.mono (prod_mono h Subset.rfl),
    fun _ _ hs ht => hv.complete (h hs) (h ht)⟩

lemma of_le (hv : CompleteVelocity k v I) {l : ℕ∞ω} (hl : 1 ≤ l) (hlk : l ≤ k) :
    CompleteVelocity l v I :=
  ⟨hl, hlk.trans hv.order, hv.ord, hv.cx.of_le hlk, hv.complete⟩

lemma cont (hv : CompleteVelocity k v I) : ContinuousOn (Function.uncurry v) (I ×ˢ univ) :=
  hv.cx.continuousOn

lemma mono_uIcc (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) :
    CompleteVelocity k v (uIcc s t) :=
  hv.mono ordConnected_Icc (hv.ord.uIcc_subset hs ht)

variable [CompleteSpace E]

theorem flow_eq (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I)
    (hγ : IsIntegralCurveOn γ v I) :
    flow v s t (γ s) = γ t := by
  have hγ' := hγ.mono (hv.ord.uIcc_subset hs ht)
  obtain ⟨η, hη, he, he'⟩ := flow_spec ⟨_, hγ', rfl⟩
  obtain ⟨M, -, R, hR, h⟩ := exists_lip hγ' ((hv.mono_uIcc hs ht).cx.of_le hv.one) isCompact_uIcc
  rw [← he']
  simpa [he, sub_eq_zero] using h Subset.rfl η hη (by simpa [he])

lemma flow_cancel (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    flow v t s (flow v s t x) = x := by
  obtain ⟨γ, hγ, rfl, he⟩ := flow_spec (hv.complete hs ht x)
  rw [← he]
  exact (hv.mono_uIcc hs ht).flow_eq right_mem_uIcc left_mem_uIcc hγ

lemma exists_solves_Icc {a b : ℝ} (hv : CompleteVelocity k v (Icc a b)) (hs : s ∈ Icc a b) (x : E) :
    ∃ γ, IsIntegralCurveOn γ v (Icc a b) ∧ γ s = x := by
  have ha := left_mem_Icc.mpr (hs.1.trans hs.2)
  obtain ⟨γ, hγ, he⟩ := hv.complete ha (right_mem_Icc.mpr ha.2) (flow v s a x)
  rw [uIcc_of_le ha.2] at hγ
  exact ⟨γ, hγ, by rw [← hv.flow_eq ha hs hγ, he, hv.flow_cancel hs ha]⟩

theorem flow_deriv (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun t => flow v s t x) (v t (flow v s t x)) I t := by
  obtain ⟨a, b, h, hs', ht', -, hn⟩ := exists_Icc_nhdsWithin₂ hv.ord hs ht
  have hv' := hv.mono ordConnected_Icc h
  obtain ⟨γ, hγ, rfl⟩ := hv'.exists_solves_Icc hs' x
  rw [hv'.flow_eq hs' ht' hγ]
  have hd := hγ t ht'
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hn
  exact hd.congr_of_mem (fun _ hr => hv'.flow_eq hs' hr hγ) ht'

theorem solves (hv : CompleteVelocity k v I) (hs : s ∈ I) (x : E) :
    IsIntegralCurveOn (fun t => flow v s t x) v I :=
  fun _ ht => hv.flow_deriv hs ht x

lemma flow_integrable (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    IntervalIntegrable (fun r => v r (flow v s r x)) volume s t :=
  ((velocity_cont hv.cont (hv.solves hs x).continuousOn).mono
    (hv.ord.uIcc_subset hs ht)).intervalIntegrable

lemma flow_disp (hv : CompleteVelocity k v I) {a b} (ha : a ∈ I) (hb : b ∈ I) (x : E) :
    flow v a b x - x = ∫ t in a..b, v t (flow v a t x) := by
  rw [integral_deriv_uIcc (hv.solves ha x) (hv.flow_integrable ha hb x)
    (hv.ord.uIcc_subset ha hb), flow_self_apply]

theorem flow_comp (hv : CompleteVelocity k v I) {r : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hr : r ∈ I) (x : E) :
    flow v t r (flow v s t x) = flow v s r x :=
  hv.flow_eq ht hr (hv.solves hs x)

theorem flow_eq' (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I)
    (hγ : IsIntegralCurveOn γ v I) (hx : γ s = x) :
    flow v s t x = γ t :=
  hx ▸ hv.flow_eq hs ht hγ

lemma flow_fixed (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I)
    (hx : ∀ r ∈ uIcc s t, v r x = 0) : flow v s t x = x :=
  (hv.mono_uIcc hs ht).flow_eq left_mem_uIcc right_mem_uIcc
    (γ := fun _ => x) (fun r hr => by simpa [hx r hr] using hasDerivWithinAt_const r (uIcc s t) x)

theorem unique (hv : CompleteVelocity k v I) (hγ : IsIntegralCurveOn γ v I)
    (hη : IsIntegralCurveOn η v I) (hs : s ∈ I) (he : γ s = η s) :
    EqOn γ η I :=
  fun _ ht => by rw [← hv.flow_eq hs ht hγ, he, hv.flow_eq hs ht hη]

lemma flow_lip (hv : CompleteVelocity k v I) (hI : IsCompact I) (hs : s ∈ I) (x : E) :
    ∃ M > 0, ∃ R > 0, ∀ r ∈ I, ∀ t ∈ I, ∀ y, ‖y - flow v s r x‖ < R →
      ‖flow v r t y - flow v s t x‖ ≤ ‖y - flow v s r x‖ * M := by
  obtain ⟨M, hM, R, hR, h⟩ := exists_lip (hv.solves hs x) (hv.cx.of_le hv.one) hI
  refine ⟨M, hM, R, hR, fun r hr t ht y hy => ?_⟩
  have hs' := hv.ord.uIcc_subset hr ht
  simpa using h hs' _ ((hv.solves hr y).mono hs') (by simpa)

theorem tendsto_flow (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I)
    {A : Type*} {l : Filter A} {s' t' : A → ℝ} {x' : A → E}
    (hs' : Tendsto s' l (𝓝[I] s)) (ht' : Tendsto t' l (𝓝[I] t)) (hx : Tendsto x' l (𝓝 x)) :
    Tendsto (fun a => flow v (s' a) (t' a) (x' a)) l (𝓝 (flow v s t x)) := by
  have hc := (hv.solves hs x).continuousOn
  apply ((hc t ht).tendsto.comp ht').congr_dist
  have hl : Tendsto (fun a => ‖x' a - flow v s (s' a) x‖) l (𝓝 0) := by
    simpa using (hx.sub ((hc s hs).tendsto.comp hs')).norm
  obtain ⟨a, b, h, hsK, -, hns, hnt⟩ := exists_Icc_nhdsWithin₂ hv.ord hs ht
  obtain ⟨M, -, R, hR, hM⟩ := (hv.mono ordConnected_Icc h).flow_lip isCompact_Icc hsK x
  have hl' := hl.mul_const M
  rw [zero_mul] at hl'
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hl'
  filter_upwards [hs' hns, ht' hnt, hl.eventually (gt_mem_nhds hR)] with a ha hb he
  rw [dist_comm, dist_eq_norm]
  exact hM _ ha _ hb _ he

theorem continuousOn_flow (hv : CompleteVelocity k v I)
    {A : Type*} [TopologicalSpace A] {S : Set A} {s t : A → ℝ} {x : A → E}
    (hs : ContinuousOn s S) (ht : ContinuousOn t S) (hx : ContinuousOn x S)
    (hms : MapsTo s S I) (hmt : MapsTo t S I) :
    ContinuousOn (fun a => flow v (s a) (t a) (x a)) S :=
  fun a ha => hv.tendsto_flow (hms ha) (hmt ha)
    ((hs a ha).tendsto_nhdsWithin hms) ((ht a ha).tendsto_nhdsWithin hmt) (hx a ha)

theorem flow_cont (hv : CompleteVelocity k v I) :
    ContinuousOn (fun p : (ℝ × ℝ) × E => flow v p.1.1 p.1.2 p.2) ((I ×ˢ I) ×ˢ univ) :=
  hv.continuousOn_flow continuousOn_fst.fst continuousOn_fst.snd continuousOn_snd
    (fun _ hp => hp.1.1) (fun _ hp => hp.1.2)

lemma continuous_flow (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) :
    Continuous (flow v s t) := by
  exact continuousOn_univ.mp (hv.continuousOn_flow continuousOn_const continuousOn_const
    continuousOn_id (fun _ _ => hs) (fun _ _ => ht))

noncomputable def homeo (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) : E ≃ₜ E where
  toFun := flow v s t
  invFun := flow v t s
  left_inv := hv.flow_cancel hs ht
  right_inv := hv.flow_cancel ht hs
  continuous_toFun := hv.continuous_flow hs ht
  continuous_invFun := hv.continuous_flow ht hs

lemma bijective (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) :
    Function.Bijective (flow v s t) :=
  (hv.homeo hs ht).bijective

end CompleteVelocity

/-! ## Existence -/

lemma exists_radial_clamp {R : ℝ} (hR : 0 < R) :
    ∃ p : E → E, LipschitzWith 2 p ∧ (∀ x, ‖p x‖ ≤ R) ∧ (∀ x, ‖p x‖ ≤ ‖x‖) ∧
      (∀ x, ‖x‖ ≤ R → p x = x) := by
  let m (x : E) := max ‖x‖ R
  let p (x : E) := (R / m x) • x
  have hm (x) : 0 < m x := hR.trans_le (le_max_right ..)
  have he (x) : m x • p x = R • x := by simp [p, smul_smul, mul_div_cancel₀ _ (hm x).ne']
  have he' (x) : m x * ‖p x‖ = R * ‖x‖ := by
    simpa [norm_smul, abs_of_pos (hm x), abs_of_pos hR] using congrArg norm (he x)
  have hp (x) : ‖p x‖ ≤ R := by
    apply le_of_mul_le_mul_left _ (hm x)
    rw [he', mul_comm]
    gcongr
    exact le_max_left ..
  refine ⟨p, ?_, hp, ?_, fun x hx => by simp [p, m, max_eq_right hx, hR.ne']⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    apply le_of_mul_le_mul_left _ (hm x)
    have h : m x • (p x - p y) = R • (x - y) - (m x - m y) • p y := by
      rw [smul_sub, he, smul_sub, sub_smul, he]
      abel
    calc
      _ = ‖m x • (p x - p y)‖ := by rw [norm_smul, Real.norm_of_nonneg (hm x).le]
      _ ≤ R * ‖x - y‖ + |m x - m y| * ‖p y‖ := by
        rw [h]
        apply (norm_sub_le ..).trans
        simp [norm_smul, abs_of_pos hR]
      _ ≤ R * ‖x - y‖ + ‖x - y‖ * R := by
        gcongr
        · exact (abs_max_sub_max_le_abs ..).trans (abs_norm_sub_norm_le ..)
        · exact hp y
      _ = R * (2 * ‖x - y‖) := by ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  · intro x
    apply le_of_mul_le_mul_left _ (hm x)
    rw [he']
    gcongr
    exact le_max_right ..

/-- Completeness criterion in Banach spaces: linear growth, derivative bounded on balls.
Precompose by a radial clamp to invoke Picard–Lindelöf globally; Gronwall on the solution
ensures the clamp is inactive. In finite dimensions we only need the linear growth
hypothesis (`ODE.CompleteFlow.CompleteVelocity.of_growth`). -/
theorem flows_of_growth [CompleteSpace E] {C : ℝ} (hv : SpatialContDiffOn 1 v (uIcc s t ×ˢ univ))
    (hg : ∀ r ∈ uIcc s t, ∀ y, ‖v r y‖ ≤ C * (1 + ‖y‖))
    (hl : ∀ R : ℝ, ∃ K, ∀ r ∈ uIcc s t, ∀ y ∈ closedBall 0 R,
      ‖fderiv ℝ (v r) y‖ ≤ K) (x : E) :
    ∃ γ, IsIntegralCurveOn γ v (uIcc s t) ∧ γ s = x := by
  have hC : 0 ≤ C := (norm_nonneg (v s 0)).trans (by simpa using hg s left_mem_uIcc 0)
  let R := (1 + ‖x‖) * Real.exp (diam (uIcc s t) * C)
  have hR : 0 < R := by unfold R; positivity
  let M : ℝ≥0 := ⟨C * (1 + R), by positivity⟩
  obtain ⟨K, hK⟩ := hl R
  obtain ⟨p, hp, hpR, hpy, hpe⟩ := exists_radial_clamp (E := E) hR
  let A := Real.toNNReal ((M : ℝ) * max (max s t - s) (s - min s t))
  have pl : IsPicardLindelof (fun r y => v r (p y)) (⟨s, left_mem_uIcc⟩ : uIcc s t)
      x A 0 M (K.toNNReal * 2) := by
    constructor
    · intro r hr
      exact ((convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun _ _ => hv.diff le_rfl ⟨hr, mem_univ _⟩)
        (fun y hy => NNReal.coe_le_coe.mp ((hK r hr y hy).trans
          (Real.le_coe_toNNReal _)))).comp hp.lipschitzOnWith (fun y _ => by simpa using hpR y)
    · exact fun _ _ => hv.fiber (mem_univ _)
    · exact fun r hr y _ => (hg r hr _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hpR y)) hC)
    · rw [NNReal.coe_zero, sub_zero]
      exact Real.le_coe_toNNReal _
  obtain ⟨γ, h0, hγ⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change IsIntegralCurveOn γ (fun r y => v r (p y)) (uIcc s t) at hγ
  refine ⟨γ, ?_, h0⟩
  intro r hr
  have hs := uIcc_subset_uIcc_left hr
  have hi := velocity_cont hv.continuousOn (hp.continuous.comp_continuousOn hγ.continuousOn)
  have h := gronwall_norm_shift (hγ.mono hs) (hi.mono hs).intervalIntegrable
    (dist_le_diam_of_mem isCompact_uIcc.isBounded hr left_mem_uIcc) hC zero_le_one
    (fun r' hr' => (hg _ (hs hr') (p (γ r'))).trans (by gcongr; exact hpy _))
  rw [h0] at h
  simpa only [hpe _ h] using hγ r hr

variable [FiniteDimensional ℝ E]

theorem CompleteVelocity.of_growth (hk : 1 ≤ k) (hk' : k ≤ ∞) (hI : I.OrdConnected)
    (hv : SpatialContDiffOn k v (I ×ˢ univ))
    (hg : ∀ ⦃s t⦄, s ∈ I → t ∈ I → ∃ C, ∀ r ∈ uIcc s t, ∀ y, ‖v r y‖ ≤ C * (1 + ‖y‖)) :
    CompleteVelocity k v I := by
  let := FiniteDimensional.proper_real E
  refine ⟨hk, hk', hI, hv, ?_⟩
  intro s t hs ht
  obtain ⟨_, h⟩ := hg hs ht
  have hv' := (hv.of_le hk).mono (prod_mono (hI.uIcc_subset hs ht) Subset.rfl)
  apply flows_of_growth hv' h
  intro R
  obtain ⟨K, hK⟩ :=
    (isCompact_uIcc.prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
      ((hv'.continuousOn_fderiv le_rfl).mono (prod_mono Subset.rfl (subset_univ _)))
  exact ⟨K, fun r hr y hy => hK (r, y) ⟨hr, hy⟩⟩

theorem CompleteVelocity.of_bound (hk : 1 ≤ k) (hk' : k ≤ ∞) (hI : I.OrdConnected)
    (hv : SpatialContDiffOn k v (I ×ˢ univ))
    (hb : ∀ ⦃s t⦄, s ∈ I → t ∈ I → ∃ C, ∀ r ∈ uIcc s t, ∀ y, ‖v r y‖ ≤ C) :
    CompleteVelocity k v I := by
  apply CompleteVelocity.of_growth hk hk' hI hv
  intro s t hs ht
  obtain ⟨C, hC⟩ := hb hs ht
  exact ⟨C, fun r hr y => (hC r hr y).trans (le_mul_of_one_le_right
    ((norm_nonneg _).trans (hC r hr y)) (by simp))⟩

theorem CompleteVelocity.of_bounded (hk : 1 ≤ k) (hk' : k ≤ ∞) (hI : I.OrdConnected)
    (hv : SpatialContDiffOn k v (I ×ˢ univ)) {C : ℝ} (hb : ∀ t ∈ I, ∀ y, ‖v t y‖ ≤ C) :
    CompleteVelocity k v I :=
  CompleteVelocity.of_bound hk hk' hI hv
    (fun _ _ hs ht => ⟨C, fun _ hr => hb _ (hI.uIcc_subset hs ht hr)⟩)

lemma CompleteVelocity.of_support {K : Set E}
    (h1 : 1 ≤ k) (hk : k ≤ ∞) (hI : I.OrdConnected)
    (hc : SpatialContDiffOn k v (I ×ˢ univ)) (hK : IsCompact K)
    (hb : ∀ t ∈ I, ∀ x ∉ K, v t x = 0) :
    CompleteVelocity k v I := by
  apply CompleteVelocity.of_bound h1 hk hI hc
  intro s t hs ht
  have sub := hI.uIcc_subset hs ht
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod hK).exists_bound_of_continuousOn
    (hc.continuousOn.mono (prod_mono sub (subset_univ _)))
  refine ⟨max C 0, fun r hr x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (r, x) ⟨hr, hx⟩).trans (le_max_left ..)
  · rw [hb r (sub hr) x hx, norm_zero]
    exact le_max_right ..

end CompleteFlow

end

end OAI.Analysis.ODE

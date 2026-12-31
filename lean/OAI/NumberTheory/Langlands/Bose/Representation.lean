module

public import OAI.NumberTheory.Langlands.Bose.Support
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Representation of Bose quotes on punctured space -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped CompactlySupported

private abbrev X (E : Type) [Zero E] := ↥(({0} : Set E)ᶜ)

local instance : LocallyCompactSpace (X E) :=
  (isClosed_singleton (x := (0:E))).isOpen_compl.locallyCompactSpace

open Classical in
private def extend : (X E →C_c ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f z := if h : z ≠ 0 then f ⟨z, h⟩ else 0
  map_add' := by intro f g; ext z; rw [Pi.add_apply]; split <;> simp
  map_smul' := by intro r f; ext z; rw [Pi.smul_apply]; split <;> simp

variable {L : (E → ℝ) →ₗ[ℝ] ℝ} {P : E → ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem extend_pos (h : Supported L P) (f : X E →C_c ℝ) (hf : 0 ≤ f) :
    0 ≤ L (extend f) := by
  have ht : IsCompact (tsupport f) := f.hasCompactSupport
  have hs := ht.image continuous_subtype_val
  have hm : (0:E) ∈ (Subtype.val '' (tsupport f))ᶜ :=
    fun ⟨x, _, he⟩ => x.prop he
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl _ hm
  let c := r / hedgeSize E
  have hp : 0 < hedgeSize E := hedgeSize_pos
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M, hM⟩ := ht.exists_bound_of_continuousOn f.continuous.continuousOn
  refine h.pos hc (show 0 ≤ |M| / r by positivity) ?_ ?_
  · intro z
    simp only [Pi.zero_apply, extend, LinearMap.coe_mk, AddHom.coe_mk]
    split
    · exact hf _
    · exact le_rfl
  · intro z
    have hn : 0 ≤ (|M| / r) * hedge E c z :=
      mul_nonneg (by positivity) (hedge_nonneg ..)
    simp only [extend, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    split
    next hz =>
      by_cases he : f ⟨z, hz⟩ = 0
      · exact he.trans_le hn
      have htz : (⟨z, hz⟩ : X E) ∈ tsupport f := subset_closure he
      have hz' : r ≤ ‖z‖ := by
        by_contra! hlt
        exact hr' (show z ∈ Metric.ball 0 r by simpa) ⟨_, htz, rfl⟩
      have hb := hedge_bound hc.le z (by simpa [c, mul_div_cancel₀ _ hp.ne'])
      calc
        _ ≤ M := le_trans (le_abs_self _) (hM _ htz)
        _ ≤ |M| := le_abs_self _
        _ = (|M| / r) * r := by rw [div_mul_cancel₀ _ hr.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hz'.trans hb) (by positivity)
    · exact hn

private def restrict (h : Supported L P) : (X E →C_c ℝ) →ₚ[ℝ] ℝ :=
  ⟨L.comp extend, fun f g he => by
    have h' := extend_pos h (g-f) (sub_nonneg.mpr he)
    rw [map_sub, map_sub, sub_nonneg] at h'
    exact h'⟩

private def representing (h : Supported L P) : Measure E :=
  (RealRMK.rieszMeasure (restrict h)).map Subtype.val

private theorem compact (h : Supported L P) {f : E → ℝ} (hf : Continuous f)
    (hz : f =ᶠ[𝓝 0] 0) {R : ℝ} (hb : ∀ z, R ≤ ‖z‖ → f z = 0) :
    Integrable f (representing h) ∧ ∫ z, f z ∂representing h = L f := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hz
  let S := Metric.closedBall (0:E) R \ Metric.ball 0 r
  have hs : IsCompact S := (isCompact_closedBall ..).diff Metric.isOpen_ball
  have hs' : S ⊆ range (Subtype.val : X E → E) := by
    rw [Subtype.range_coe]
    rintro z ⟨_, hz⟩ (rfl : z = 0)
    exact hz (Metric.mem_ball_self hr)
  have ht : IsCompact ((Subtype.val : X E → E) ⁻¹' S) := by
    rw [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_of_subset hs']
    exact hs
  have hsup : HasCompactSupport (fun z : X E => f z) := by
    refine .of_support_subset_isCompact ht (fun z hne => ⟨?_, fun hm => hne (hr' hm)⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    exact hne (hb _ hn.le)
  let g : X E →C_c ℝ := ⟨⟨_, hf.comp continuous_subtype_val⟩, hsup⟩
  have e : extend g = f := by
    ext z
    simp only [extend, LinearMap.coe_mk, AddHom.coe_mk]
    split
    · rfl
    · next hn => rw [not_ne_iff.mp hn, hz.self_of_nhds]; rfl
  rw [representing, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  refine ⟨g.integrable, (RealRMK.integral_rieszMeasure (restrict h) g).trans ?_⟩
  change L (extend g) = _
  rw [e]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hedge_tail (h : Supported L P)
    (ht : ∀ v, Tendsto (P v) atTop (𝓝 0)) :
    Tendsto (fun c => L (hedge E c)) atTop (𝓝 0) := by
  have hu v : Tendsto (fun c => L (hinge v c)) atTop (𝓝 0) :=
    (ht v).congr' ((eventually_gt_atTop 0).mono fun _ hc => (h.rate v hc).symm)
  let b := stdOrthonormalBasis ℝ E
  simp only [hedge, map_sum, map_smul, map_add, smul_eq_mul]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    ((hu (b i)).add (hu (-b i))).const_mul 2)

private def ramp (r : ℝ) (z : E) := min (max (hedgeSize E * r + 1 - ‖z‖) 0) 1

section
omit [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem ramp_nonneg (r) (z : E) : 0 ≤ ramp r z :=
  le_min (le_max_right ..) zero_le_one

omit [FiniteDimensional ℝ E] in
private theorem ramp_one {r} {z : E} (hz : ‖z‖ ≤ hedgeSize E * r) :
    ramp r z = 1 := min_eq_right (le_max_of_le_left (by linarith))

private theorem ramp_bound (h : Supported L P) {f : E → ℝ} (hn : 0 ≤ f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z, f z ≤ C * ‖z‖) {r : ℝ} (hr : 0 < r) :
    L (ramp r * f) ∈ Icc (L f - C * L (hedge E r)) (L f) := by
  have hlo : 0 ≤ f - ramp r * f :=
    sub_nonneg.mpr (fun z => mul_le_of_le_one_left (hn z) (min_le_right ..))
  have hup : f - ramp r * f ≤ C • hedge E r := by
    intro z
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total ‖z‖ (hedgeSize E * r) with hz|hz
    · rw [ramp_one hz, one_mul, sub_self]
      exact mul_nonneg hc (hedge_nonneg ..)
    calc
      _ ≤ f z := sub_le_self _ (mul_nonneg (ramp_nonneg ..) (hn z))
      _ ≤ C * ‖z‖ := hb _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hedge_bound hr.le z hz) hc
  have u := h.pos hr hc hlo hup
  have v := h.pos hr hc (sub_nonneg.mpr hup) (sub_le_self _ hlo)
  rw [map_sub] at u
  rw [map_sub, map_smul, map_sub, smul_eq_mul] at v
  constructor <;> linarith

end

private theorem monotone_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} {g : ℕ → A → ℝ} {a : ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hg : ∀ n, Integrable (g n) μ)
    (hpos : ∀ n x, 0 ≤ g n x) (hm : ∀ x, Monotone fun n => g n x)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (ha : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 a)) :
    Integrable f μ ∧ ∫ x, f x ∂μ = a := by
  have e : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal a := by
    have h := ENNReal.tendsto_ofReal ha
    simp only [ofReal_integral_eq_lintegral_ofReal (hg _) (ae_of_all _ (hpos _))] at h
    exact tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hg n).1.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x _ _ hn => ENNReal.ofReal_le_ofReal (hm x hn))
      (ae_of_all _ fun x => ENNReal.tendsto_ofReal (ht x))) h
  have hp : 0 ≤ a := ge_of_tendsto' ha fun n => integral_nonneg (hpos n)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable, e,
    ENNReal.toReal_ofReal hp]
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, rfl⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn), e]
  exact ENNReal.ofReal_lt_top

private theorem represent (h : Supported L P)
    (ht : ∀ v, Tendsto (P v) atTop (𝓝 0)) {f : E → ℝ} (hn : 0 ≤ f)
    (hf : Continuous f) (hz : f =ᶠ[𝓝 0] 0) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z, f z ≤ C * ‖z‖) :
    Integrable f (representing h) ∧ ∫ z, f z ∂representing h = L f := by
  have eq (r : ℝ) : Integrable (ramp r * f) (representing h) ∧
      ∫ z, (ramp r * f : E → ℝ) z ∂representing h = L (ramp r * f) := by
    refine compact h (Continuous.mul (show Continuous (ramp r : E → ℝ) by unfold ramp; fun_prop) hf) ?_
      (R := hedgeSize E*r+1) ?_
    · filter_upwards [hz] with z he
      simp [he]
    · intro z hz
      rw [Pi.mul_apply, ramp, max_eq_right (sub_nonpos.mpr hz),
        min_eq_left zero_le_one, zero_mul]
  have hp : 0 < hedgeSize E := hedgeSize_pos
  refine monotone_integral (g := fun n => ramp n * f) hf.measurable hn
    (fun _ => (eq _).1) (fun _ z => mul_nonneg (ramp_nonneg ..) (hn z)) ?_ ?_ ?_
  · intro z n m hn'
    exact mul_le_mul_of_nonneg_right (by unfold ramp; gcongr) (hn z)
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hp).eventually
      (eventually_ge_atTop ‖z‖)] with n he
    rw [Pi.mul_apply, ramp_one he, one_mul]
  · simp only [(eq _).2]
    have hl : Tendsto (fun r => L f - C * L (hedge E r)) atTop (𝓝 (L f)) := by
      simpa using (tendsto_const_nhds (x := L f)).sub ((hedge_tail h ht).const_mul C)
    have e := (eventually_gt_atTop 0).mono fun r hr => ramp_bound h hn hc hb hr
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (e.mono fun _ hr => hr.1) (e.mono fun _ hr => hr.2)).comp tendsto_natCast_atTop_atTop

/-- Represent any one regular quote, retaining all positive-strike call prices. -/
public theorem SegmentLaw.represents {Q : (E → ℝ) → ℝ → Prop}
    (H : SegmentLaw Q P) (ht : ∀ v, Tendsto (P v) atTop (𝓝 0))
    {f : E → ℝ} {a : ℝ} (ha : Q f a)
    (hn : 0 ≤ f) (hf : Continuous f) (hz : f =ᶠ[𝓝 0] 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z, f z ≤ C * ‖z‖) :
    ∃ μ, Hits μ P ∧ Integrable f μ ∧ ∫ z, f z ∂μ = a := by
  obtain ⟨L, h, rfl⟩ := H.support ha
  have eq (v : E) {c} (hc : 0 < c) :
      Integrable (hinge v c) (representing h) ∧
      ∫ z, hinge v c z ∂representing h = P v c := by
    rw [← h.rate v hc]
    refine represent h ht (hinge_nonneg v c) (continuous_hinge ..) ?_ (norm_nonneg v) ?_
    · filter_upwards [(isOpen_lt (show Continuous (fun z => ⟪v, z⟫) by fun_prop)
        continuous_const).mem_nhds (show ⟪v, 0⟫ < c by simpa)] with z hz
      exact max_eq_right (sub_nonpos.mpr (le_of_lt hz))
    · intro z
      exact max_le ((sub_le_self _ hc.le).trans (real_inner_le_norm v z)) (by positivity)
  exact ⟨_, ⟨fun _ _ hc => (eq _ hc).1, fun _ _ hc => (eq _ hc).2⟩,
    represent h ht hn hf hz hc hb⟩

end OAI.NumberTheory.Langlands.Bose

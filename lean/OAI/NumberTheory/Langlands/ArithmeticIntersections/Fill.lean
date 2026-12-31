module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.Profile.Conv
import OAI.Analysis.Langlands.FiniteShift

/-!
# Filling in prescribed values

Finite-dimensional interpolation and cutoffs (P1 stabilization:interpolation),
from arbitrarily small finite-energy signals and semienergy laws alone.
We allow extra regularity: to avoid needing smoothness of the target vectors,
we can insert an *additional* convolution by a smooth probability density.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands
open _root_.MeasureTheory TopologicalSpace Function Filter Set TimeGroup
open scoped ENNReal NNReal Pointwise Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {E : (TimeGroup G → ℝ) → ℝ≥0∞}

local notation "Z" => TimeGroup G
local notation "μ" => kappa G

theorem HasTinyBumps.exists_unit (ht : HasTinyBumps E) (hE : Semienergy E)
    (U : Set Z) (hU : U ∈ 𝓝 1) :
    ∃ f : Profile G, support f ⊆ U ∧ f.mass = 1 ∧ E f ≠ ∞ := by
  obtain ⟨f, hf, hpos, he⟩ := ht U hU
  let c : ℝ≥0 := ⟨f.mass⁻¹, inv_nonneg.mpr hpos.le⟩
  refine ⟨c • f, fun x hx ↦ hf (subset_tsupport _ ?_), ?_, ?_⟩
  · rw [mem_support, Profile.smul_apply] at hx
    exact right_ne_zero_of_mul hx
  · rw [Profile.mass_smul]
    exact inv_mul_cancel₀ hpos.ne'
  rw [Profile.coe_smul, hE.smul f.isSignal f.nonneg]
  exact ENNReal.mul_ne_top (by finiteness) he

variable [SecondCountableTopology G]

/-- Regularity condition that can be imposed by convolution with arbitrarily small kernels. -/
structure Regularity (Extra : (Z → ℝ) → Prop) : Prop where
  bump (U : Set Z) (hU : U ∈ 𝓝 1) : ∃ f : Profile G, support f ⊆ U ∧ f.mass = 1 ∧ Extra f
  left {f g} : IsSignal f → IsSignal g → Extra f → Extra (mulConv μ f g)
  right {f g} : IsSignal f → IsSignal g → Extra g → Extra (mulConv μ f g)

variable {Extra : (TimeGroup G → ℝ) → Prop}

theorem Semienergy.conv_three (hE : Semienergy E) (f g h : Profile G)
    (hg : E g ≠ ∞) (hh : E h ≠ ∞) :
    E (f.convolve (g.convolve h)) ≤ ENNReal.ofReal f.mass ^ 2 * E g * E h := by
  have t := hE.measure_conv g.isSignal g.nonneg hg h.isSignal h.nonneg hh
    _ (densityMeasure_finite f.integrable f.nonneg) f.isSignal.densityMeasure_compact
  rw [measConv_densityMeasure f.measurable f.nonneg, densityMeasure_univ f.integrable f.nonneg]
    at t
  exact t

theorem Semienergy.exists_smoother (hE : Semienergy E) (ht : HasTinyBumps E)
    (hR : Regularity Extra) (U : Set Z) (hU : U ∈ 𝓝 1) :
    ∃ (k : Profile G) (M : ℝ≥0), support k ⊆ U ∧ k.mass = 1 ∧ Extra k ∧
      ∀ f : Profile G, E (f.convolve k) ≤ ENNReal.ofReal f.mass ^ 2 * ↑M := by
  obtain ⟨V, hV, -, -, hVU⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨W, hW, -, -, hWV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  obtain ⟨A, hA, hA1, hAe⟩ := ht.exists_unit hE W hW
  obtain ⟨B, hB, hB1, hBr⟩ := hR.bump V hV
  refine ⟨B.convolve (A.convolve A), (E A * E A).toNNReal, ?_, ?_, ?_, ?_⟩
  · have h := (A.support_convolve A).trans ((mul_subset_mul hA hA).trans hWV)
    exact (B.support_convolve _).trans ((mul_subset_mul hB h).trans hVU)
  · simp [hB1, hA1]
  · exact hR.left B.isSignal (A.convolve A).isSignal hBr
  · intro f
    rw [← Profile.convolve_assoc, ENNReal.coe_toNNReal (ENNReal.mul_ne_top hAe hAe)]
    apply (hE.conv_three _ A A hAe hAe).trans
    rw [Profile.mass_convolve, hB1, mul_one, mul_assoc]

variable [T2Space G]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
private theorem localize {K L U : Set Z}
    (hK : IsCompact K) (hL : IsCompact L) (hU : IsOpen U)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U) :
    ∃ M, IsCompact M ∧ M ⊆ U ∧ ∃ W ∈ 𝓝 1,
      L * W ⊆ M ∧ ∀ᶠ x in nhdsSet K, ∀ y ∈ W, x * y⁻¹ ∈ L := by
  obtain ⟨M, hm, hl, h⟩ := exists_compact_between hL hU hLU
  have near : K ×ˢ {1} ⊆ (fun p : Z × Z ↦ p.1 * p.2⁻¹) ⁻¹' interior L := by
    simpa [subset_def] using hKL
  have far : L ×ˢ {1} ⊆ (fun p : Z × Z ↦ p.1 * p.2) ⁻¹' interior M := by
    simpa [subset_def] using hl
  obtain ⟨N, V, hn, hv, hkn, hv1, hn'⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_interior.preimage (by fun_prop)) near
  obtain ⟨T, W, -, hw, ht, hw1, hf⟩ := generalized_tube_lemma hL isCompact_singleton
    (isOpen_interior.preimage (by fun_prop)) far
  refine ⟨M, hm, h, _, inter_mem (hv.mem_nhds <| hv1 rfl) (hw.mem_nhds <| hw1 rfl), ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact interior_subset (@hf (x,y) ⟨ht hx, hy.2⟩)
  · filter_upwards [hn.mem_nhdsSet.mpr hkn] with x hx y hy
    exact interior_subset (@hn' (x,y) ⟨hx, hy.1⟩)

theorem Semienergy.hasCutoffs (hE : Semienergy E) (ht : HasTinyBumps E)
    (hR : Regularity Extra) : HasCutoffs E Extra := by
  intro K U hK hU hKU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨M, hM, hMU, W, hW, hLW, hwn⟩ := localize hK hL hU hKL hLU
  obtain ⟨k, C, hs, h1, hk, he⟩ := hE.exists_smoother ht hR W hW
  let f := Profile.strip hL.measurableSet hL.closure 1
  refine ⟨f.convolve k, f.continuous_convolve k, hR.right f.isSignal k.isSignal hk,
    (f.convolve k).hasCompactSupport, ?_, ?_, (f.convolve k).nonneg, ?_, ?_⟩
  · exact (closure_minimal ((f.support_convolve k).trans
      ((mul_subset_mul support_indicator_subset hs).trans hLW)) hM.isClosed).trans hMU
  · filter_upwards [hwn] with x hx
    rw [Profile.convolve_apply', ← h1]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : k y = 0
    · simp [hy]
    · simp [f, hx y (hs hy)]
  · intro x
    rw [Pi.one_apply, ← Profile.norm_apply]
    calc
      _ ≤ 1 * ∫ y, ‖k y‖ ∂μ := by
        refine norm_mulConv_le_left (f := f.toFun) (fun y ↦ ?_) k.integrable x
        rw [Profile.norm_apply]
        by_cases hy : y ∈ L <;> simp [f, hy]
      _ = k.mass := by simp only [one_mul, Profile.norm_apply, Profile.mass]
      _ = 1 := h1
  · exact ne_top_of_le_ne_top (by finiteness) (he f)

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem restrict_space {V : Submodule ℝ C(Z, ℝ)} {S : Set V} (hS : IsCompact S)
    {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ p ∈ S, ∀ x ∈ K, 0 < p.val x) :
    ∃ (O : Set V) (L : Set Z) (B : ℝ), IsOpen O ∧ S ⊆ O ∧ IsCompact L ∧
      K ⊆ interior L ∧ L ⊆ U ∧
      ∀ p ∈ O, ∀ x ∈ L, 0 < p.val x ∧ p.val x ≤ B := by
  have hc : Continuous (fun q : V × Z ↦ q.1.val q.2) := by fun_prop
  obtain ⟨C, hC⟩ := (hS.prod hK).bddAbove_image hc.continuousOn
  have sub : S ×ˢ K ⊆ (fun q : V × Z ↦ q.1.val q.2) ⁻¹' Ioo 0 (C+1) :=
    fun _ hx ↦ ⟨hpos _ hx.1 _ hx.2, (hC (mem_image_of_mem _ hx)).trans_lt (lt_add_one _)⟩
  obtain ⟨O, N, ho, hn, hso, hkn, h⟩ :=
    generalized_tube_lemma hS hK (isOpen_Ioo.preimage hc) sub
  obtain ⟨L, hL, hkl, hlu⟩ := exists_compact_between hK (hn.inter hU) (subset_inter hkn hKU)
  refine ⟨O, L, C+1, ho, hso, hL, hkl, hlu.trans inter_subset_right, fun p hp x hx ↦ ?_⟩
  obtain ⟨a,b⟩ := @h (p,x) ⟨hp, (hlu hx).1⟩
  exact ⟨a,b.le⟩

private theorem clip_isSignal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {L : Set X} (hL : IsCompact L) (p : C(X, ℝ)) :
    IsSignal (L.indicator p) := by
  have hi := (IsSignal.indicator_const (1 : ℝ) hL.measurableSet hL.closure).mul_continuous
    p.continuous
  have he : (L.indicator fun _ ↦ (1 : ℝ)) * (p : X → ℝ) = L.indicator p := by
    ext x; by_cases hx : x ∈ L <;> simp [hx]
  rwa [he] at hi

private theorem linear_clip {L : Set Z} (hL : IsCompact L) (k : Profile G) :
    ∃ T : C(Z, ℝ) →ₗ[ℝ] C(Z, ℝ),
      ∀ p, (T p : Z → ℝ) = mulConv μ (L.indicator p) k := by
  let t (p : C(Z, ℝ)) : C(Z, ℝ) :=
    ⟨_, (clip_isSignal hL p).continuous_mulConv («μ» := μ) k.isSignal⟩
  refine ⟨⟨⟨t, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · intro p q
    ext x
    change mulConv μ (L.indicator ((p : Z → ℝ) + (q : Z → ℝ))) k x = _
    rw [indicator_add', add_mulConv (clip_isSignal hL p) (clip_isSignal hL q) k.isSignal]
    rfl
  · intro c p
    ext x
    change mulConv μ (L.indicator (c • (p : Z → ℝ))) k x = _
    have : L.indicator (c • (p : Z → ℝ)) = c • L.indicator p := by
      ext y; by_cases hy : y ∈ L <;> simp [hy]
    rw [this, smul_mulConv]
    rfl

theorem Semienergy.interpolates (hE : Semienergy E) (ht : HasTinyBumps E)
    (hR : Regularity Extra) : Interpolates E Extra := by
  intro V _ hV S hS K U hK _ hU hKU hpos
  obtain ⟨O, L, B, hO, hSO, hL, hKL, hLU, hB⟩ := restrict_space hS hK hU hKU hpos
  obtain ⟨M, hM, hMU, W, hW, hLW, hwn⟩ := localize hK hL hU hKL hLU
  obtain ⟨N, hN, hinv⟩ := invert_small_averaging hV hS hO hSO
  obtain ⟨k, C, hs, h1, hk, he⟩ := hE.exists_smoother ht hR _ (inter_mem hW hN)
  have hk1 : (∫ x, k x ∂μ) = 1 := h1
  obtain ⟨D, hD, hav⟩ := hinv (densityMeasure μ k)
    ⟨by rw [densityMeasure_univ k.integrable k.nonneg, hk1, ENNReal.ofReal_one]⟩
    ((ae_densityMeasure_mem_support μ k.measurable).mono fun _ hx ↦ (hs hx).2)
  obtain ⟨t, ht⟩ := linear_clip hL k
  let T := t ∘ₗ V.subtype ∘ₗ D.toLinearMap
  have hT (p) : (T p : Z → ℝ) = mulConv μ (L.indicator (D p).val) k := ht _
  let b := Profile.strip hL.measurableSet hL.closure B.toNNReal
  refine ⟨T, M, b.mass.toNNReal ^ 2 * C, hM, hMU, ?_, ?_, ?_⟩
  · intro p
    rw [hT]
    refine ⟨(support_mulConv ..).trans ?_, hR.right (clip_isSignal hL _) k.isSignal hk⟩
    exact (mul_subset_mul support_indicator_subset (hs.trans inter_subset_left)).trans hLW
  · filter_upwards [hwn] with x hx p
    rw [hT, mulConv_eq_swap, ← hav p x, integral_densityMeasure k.measurable k.nonneg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases h : k y = 0
    · simp [h]
    · simp [hx y (hs h).1, mul_comm]
  · intro p hp
    let f : Profile G := ⟨_, clip_isSignal hL (D p).val,
      indicator_nonneg fun x hx ↦ (hB _ (hD hp) x hx).1.le⟩
    have hf : f ≤ b := by
      intro x
      by_cases hx : x ∈ L
      · simpa [f, b, hx] using
          (hB _ (hD hp) x hx).2.trans (Real.le_coe_toNNReal B)
      · simp [f, b, hx]
    rw [hT, ENNReal.coe_mul, ENNReal.coe_pow]
    refine ⟨(f.convolve k).nonneg, (he f).trans ?_⟩
    exact mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (Profile.mass_le_mass hf)) _) _

theorem Semienergy.isEnergy (hE : Semienergy E) (ht : HasTinyBumps E) :
    IsEnergy E := by
  have h : Regularity (fun _ : Z → ℝ ↦ True) :=
    { bump := by
        intro U hU
        obtain ⟨f, hs, h1, -⟩ := ht.exists_unit hE U hU
        exact ⟨f, hs, h1, trivial⟩
      left := fun _ _ _ ↦ trivial
      right := fun _ _ _ ↦ trivial }
  exact ⟨hE, hE.hasCutoffs ht h, hE.interpolates ht h⟩

omit [T2Space G] in
theorem IsEnergy.hasTinyBumps (hE : IsEnergy E) : HasTinyBumps E := by
  intro U hU
  obtain ⟨f, hc, -, hs, hu, he, h0, -, hf⟩ :=
    hE.cutoff {1} (interior U) isCompact_singleton isOpen_interior
      (singleton_subset_iff.mpr <| mem_interior_iff_mem_nhds.mpr hU)
  have hi := IsSignal.of_continuous hc hs
  have h1 : f 1 = 1 := (show ∀ᶠ x in 𝓝 (1 : Z), f x = 1 from by simpa using he).self_of_nhds
  exact ⟨⟨f, hi, h0⟩, hu.trans interior_subset,
    integral_pos_of_integrable_nonneg_nonzero hc hi.integrable h0 (h1 ▸ one_ne_zero), hf⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections

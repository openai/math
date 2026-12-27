module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Positivity of the Laplacian

For a subharmonic function, the curvature distribution is positive.
We move the circle mean onto a test function and differentiate the
mean radius twice at zero.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential


namespace Local

private abbrev μ : Measure (ℂ × ℂ) := (circ 0 1).prod volume

private def G (f : ℂ → ℝ) (A : ℂ → ℂ → ℝ) (t : ℝ) (p : ℂ × ℂ) : ℝ :=
  f p.2 * A p.1 (p.2 + t • p.1)

private structure Good (A : ℂ → ℂ → ℝ) : Prop where
  cont : Continuous (Function.uncurry A)
  compact : ∃ K : Set ℂ, IsCompact K ∧ ∀ z w, A z w ≠ 0 → w ∈ K

section

variable {A B : ℂ → ℂ → ℝ} {f : ℂ → ℝ}

private lemma Good.measurable (h : Good A) (hf : Measurable f) (t : ℝ) :
    Measurable (G f A t) :=
  (hf.comp measurable_snd).mul (h.cont.measurable.comp
    (measurable_fst.prodMk (measurable_snd.add ((measurable_const (a := t)).smul measurable_fst))))

private lemma Good.bound (h : Good A) (hf : LocallyIntegrable f) (R : ℝ) :
    ∃ b : ℂ × ℂ → ℝ, Integrable b μ ∧
      ∀ᵐ p ∂μ, ∀ t ∈ closedBall (0 : ℝ) R, ‖G f A t p‖ ≤ b p := by
  obtain ⟨K, hK, hA⟩ := h.compact
  obtain ⟨C, hC⟩ := ((isCompact_sphere 0 1).prod hK).exists_bound_of_continuousOn
    h.cont.continuousOn
  have hi : Integrable ((cthickening R K).indicator f) :=
    (integrable_indicator_iff hK.cthickening.measurableSet).mpr
      (hf.integrableOn_isCompact hK.cthickening)
  refine ⟨fun p ↦ ‖(cthickening R K).indicator f p.2‖ * |C|,
    ((measurePreserving_snd.integrable_comp hi.1).mpr hi).norm.mul_const _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae circ_unit] with ⟨z,w⟩ hz t ht
  change ‖z‖ = 1 at hz
  simp only [G, norm_mul]
  by_cases hz' : A z (w + t • z) = 0
  · rw [hz', norm_zero, mul_zero]
    positivity
  have hm := hA _ _ hz'
  have hw : w ∈ cthickening R K := mem_cthickening_of_dist_le _ _ _ _ hm (by
    simpa [norm_smul, hz] using ht)
  rw [indicator_of_mem hw]
  exact mul_le_mul_of_nonneg_left
    ((hC (z,_) ⟨by simpa using hz, hm⟩).trans (le_abs_self C)) (norm_nonneg _)

private lemma Good.integrable (h : Good A) (hf : LocallyIntegrable f)
    (hm : Measurable f) (t : ℝ) :
    Integrable (G f A t) μ := by
  obtain ⟨_, hi, hb⟩ := h.bound hf ‖t‖
  exact hi.mono' (h.measurable hm t).aestronglyMeasurable
    (hb.mono fun p hp ↦ hp t (by simp))

private lemma Good.deriv (h : Good A) (h' : Good B) (hf : LocallyIntegrable f)
    (hm : Measurable f)
    (hd : ∀ z w (s : ℝ), HasDerivAt (fun t ↦ A z (w + t • z)) (B z (w + s • z)) s)
    (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ p, G f A s p ∂μ) (∫ p, G f B t p ∂μ) t := by
  obtain ⟨_, hi, hb⟩ := h'.bound hf (‖t‖+1)
  have hn : closedBall 0 (‖t‖+1) ∈ 𝓝 t := closedBall_mem_nhds_of_mem (by simp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall fun s ↦ (h.integrable hf hm s).1)
    (h.integrable hf hm t) (h'.integrable hf hm t).1 hb hi
    (Eventually.of_forall fun p s _ ↦ (hd _ _ s).const_mul _)).2

end

private lemma good {φ : ℂ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Good (fun _ ↦ φ) :=
  ⟨hc.comp continuous_snd, tsupport φ, hk, fun _ _ h ↦ subset_tsupport φ h⟩

variable {F φ : ℂ → ℝ}

/-- Work with a globally locally integrable representative, needing the mean
property only at small radii and on the support of φ. -/
private structure Mean (F φ : ℂ → ℝ) : Prop where
  meas : Measurable F
  loc : LocallyIntegrable F
  mean : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → ∀ᵐ w, φ w ≠ 0 →
    F w ≤ ∫ z, F z ∂circ w ‖-(t : ℂ)‖

private lemma minimum (h : Mean F φ)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (hn : 0 ≤ φ) :
    ∀ᶠ t in 𝓝 0, ∫ p, G F (fun _ ↦ φ) 0 p ∂μ ≤
      ∫ p, G F (fun _ ↦ φ) t p ∂μ := by
  filter_upwards [h.mean] with t hmean
  by_cases ht : t = 0
  · exact ht ▸ le_rfl
  have hi := (good hc hk).integrable h.loc h.meas
  let m (p : ℂ × ℂ) := (p.1, p.2 + -(t • p.1))
  have mp : MeasurePreserving m μ μ :=
    (MeasurePreserving.id _).skew_product (g := fun z w ↦ w + -(t • z))
      (measurable_snd.add (((measurable_const (a := t)).smul measurable_fst).neg))
      (Eventually.of_forall fun _ ↦ (measurePreserving_add_right _ _).map_eq)
  have hi' := (mp.integrable_comp (hi t).1).mpr (hi t)
  conv_rhs =>
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact (hi t).1)]
  dsimp only [Function.comp_def] at hi'
  rw [integral_prod_symm _ (hi 0), integral_prod_symm _ hi']
  refine integral_mono_ae (hi 0).integral_prod_right hi'.integral_prod_right ?_
  filter_upwards [hmean ht] with w hw
  simp [G, m, integral_mul_const]
  by_cases hφ : φ w = 0
  · simp [hφ]
  apply mul_le_mul_of_nonneg_right _ (hn w)
  have hm := hw hφ
  have mp' := circ_affine w (-(t : ℂ))
  rw [← mp'.map_eq, integral_map mp'.measurable.aemeasurable
    h.meas.aestronglyMeasurable] at hm
  simpa [Complex.real_smul] using hm

private lemma second {F F' : ℝ → ℝ} {F'' : ℝ}
    (hm : ∀ᶠ t in 𝓝 0, F 0 ≤ F t) (hd : ∀ t, HasDerivAt F (F' t) t)
    (hd' : HasDerivAt F' F'' 0) : 0 ≤ F'' := by
  have hz : F' 0 = 0 :=
    (show IsLocalMin F 0 from hm).hasDerivAt_eq_zero (hd 0)
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((hd'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds h)).and
      (hm.filter_mono nhdsWithin_le_nhds))
  have hb : 0 < b := hb
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope F F' hb
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  apply (show slope F' 0 c < 0 from (hb' ⟨hc.1,hc.2.le⟩).1).not_ge
  rw [slope_def_field, hz, hc']
  simp only [sub_zero]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr
    ((hb' ⟨hb, le_rfl⟩).2)) hb.le) hc.1.le

private def H (φ : ℂ → ℝ) (z w : ℂ) :=
  fderiv ℝ (fderiv ℝ φ) w z z

open InnerProductSpace

open scoped Laplacian

private lemma trace {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    H φ z w + H φ (Complex.I * z) w = Δ φ w := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  change _ = H φ 1 w + H φ Complex.I w
  have hz2 : z.re^2 + z.im^2 = 1 := by
    simpa [Complex.normSq_apply, hz, sq] using (Complex.sq_norm z).symm
  calc
    _ = H φ (z.re • 1 + z.im • Complex.I) w +
        H φ (z.re • Complex.I - z.im • 1) w := by
      congr 2 <;> apply Complex.ext <;> simp
    _ = (z.re^2 + z.im^2) * (H φ 1 w + H φ Complex.I w) := by
      simp only [H, map_add, map_sub, map_smul, add_apply,
        sub_apply, smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hz2, one_mul]

private lemma lap_pos_aux (h : Mean F φ)
    (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) (hn : 0 ≤ φ) :
    0 ≤ ∫ w, F w * Δ φ w := by
  have hc₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hc.fderiv_right le_rfl
  have hc₂ := hc₁.continuous_fderiv (by simp)
  have h₁ : Good (fun z w ↦ fderiv ℝ φ w z) := by
    refine ⟨(hc₁.continuous.comp continuous_snd).clm_apply continuous_fst, _,
      hk.fderiv ℝ, fun z w hz ↦ subset_tsupport _ ?_⟩
    exact fun e ↦ hz (by simp [e])
  have h₂ : Good (H φ) := by
    refine ⟨((hc₂.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst, _,
      (hk.fderiv ℝ).fderiv ℝ, fun z w hz ↦ subset_tsupport _ ?_⟩
    exact fun e ↦ hz (by simp [H, e])
  have hw (z w : ℂ) (t : ℝ) : HasDerivAt (fun s ↦ w + s • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add w
  let g := G F (H φ) 0
  have hi := h.loc
  have hm := h.meas
  have hp : 0 ≤ ∫ p, g p ∂μ := by
    refine second (minimum h hc.continuous hk hn)
      ((good hc.continuous hk).deriv h₁ hi hm ?_) (h₁.deriv h₂ hi hm ?_ 0)
    · exact fun z w t ↦ (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hw z w t)
    · intro z w t
      simpa [H] using ((hc₁.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hw z w t)).clm_apply (hasDerivAt_const t z)
  let rot := Prod.map (Complex.I * ·) (id : ℂ → ℂ)
  have mp : MeasurePreserving rot μ μ :=
    MeasurePreserving.prod (by simpa using circ_affine 0 Complex.I) (.id _)
  have hg : Integrable g μ := h₂.integrable hi hm _
  have hp' : 0 ≤ ∫ p, (g ∘ rot) p ∂μ := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hg.1)]
      at hp
    exact hp
  calc
    _ ≤ ∫ p, g p + (g ∘ rot) p ∂μ := by
      rw [integral_add hg ((mp.integrable_comp hg.1).mpr hg)]
      exact add_nonneg hp hp'
    _ = ∫ p, F p.2 * Δ φ p.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae circ_unit] with p hz
      simp [g, rot, G, ← mul_add, trace hz]
    _ = _ := by
      rw [integral_fun_snd (fun w ↦ F w * Δ φ w)]
      simp

variable {s : Set ℂ} {f : ℂ → EReal}

/-- Positivity of the distributional Laplacian. -/
lemma Proper.lap_pos (hf : Proper f s)
    (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ s) (hn : 0 ≤ φ) :
    0 ≤ ∫ w, (f w).toReal * Δ φ w := by
  obtain ⟨δ,hδ,hK⟩ := hk.exists_cthickening_subset_open hf.isOpen hs
  let K := cthickening δ (tsupport φ)
  have hKc : IsCompact K := hk.cthickening
  have hsub : tsupport φ ⊆ K := self_subset_cthickening _
  let F := K.indicator (fun w ↦ (f w).toReal)
  have hF (w) (hw : w ∈ K) : F w = (f w).toReal := indicator_of_mem hw _
  have e (w) : (f w).toReal * Δ φ w = F w * Δ φ w := by
    by_cases hw : Δ φ w = 0
    · simp [hw]
    · rw [hF w (hsub (tsupport_laplacian_subset _ (subset_tsupport _ hw)))]
  simp_rw [e]
  refine lap_pos_aux ⟨?_, ?_, ?_⟩ hc hk hn
  · obtain ⟨g,hg,he⟩ := hf.extends_usc
    have : F = K.indicator (fun w ↦ (g w).toReal) :=
      indicator_congr (fun w hw ↦ by rw [he (hK hw)])
    rw [this]
    exact hg.measurable.ereal_toReal.indicator hKc.measurableSet
  · exact ((integrable_indicator_iff hKc.measurableSet).mpr
      (hf.locallyIntegrableOn.integrableOn_compact_subset hK hKc)).locallyIntegrable
  · filter_upwards [closedBall_mem_nhds 0 hδ] with t ht ht'
    simp only [norm_neg, Complex.norm_real]
    have hr := norm_pos_iff.mpr ht'
    have hle : ‖t‖ ≤ δ := by simpa using ht
    filter_upwards [hf.ae_ne_bot] with w hw hφ
    have hw' := subset_tsupport φ hφ
    have hsub' : closedBall w ‖t‖ ⊆ K :=
      (closedBall_subset_closedBall hle).trans (closedBall_subset_cthickening hw' _)
    rw [hF w (hsub hw')]
    refine (hf.leMean_circ (hw (hs hw')) hr (hsub'.trans hK)).le.trans
      (integral_congr_ae ?_).le
    filter_upwards [ae_circ w hr.le] with z hz
    exact (hF z (hsub' (sphere_subset_closedBall hz))).symm

/-! ## Measure representing the Laplacian

Positive extension of the functional on smooth tests on s, to all
continuous compactly supported functions there, then RMK.
-/

open CompactlySupported

open Classical in
private def byZero : C_c(s, ℝ) →ₗ[ℝ] (ℂ → ℝ) where
  toFun x z := if h : z ∈ s then x ⟨z,h⟩ else 0
  map_add' x y := by ext z; by_cases h : z ∈ s <;> simp [h]
  map_smul' r x := by ext z; by_cases h : z ∈ s <;> simp [h]

private lemma byZero_compact (x : C_c(s, ℝ)) :
    HasCompactSupport (byZero x) ∧ tsupport (byZero x) ⊆ s := by
  have hc := x.hasCompactSupport.image continuous_subtype_val
  have h : tsupport (byZero x) ⊆ (↑) '' tsupport x := by
    refine closure_minimal ?_ hc.isClosed
    intro z hz
    simp [byZero] at hz
    obtain ⟨hz,hx⟩ := hz
    exact ⟨⟨z,hz⟩, subset_tsupport x hx, rfl⟩
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) h, h.trans (image_subset_iff.mpr
    (fun z _ ↦ z.prop))⟩

private def smooth (s : Set ℂ) : Submodule ℝ C_c(s, ℝ) where
  carrier := {x | ContDiff ℝ ∞ (byZero x)}
  zero_mem' := by simp; exact contDiff_const
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, map_add]
    exact fun h g ↦ h.add g
  smul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, map_smul]
    exact fun c _ h ↦ h.const_smul c

private lemma cont (x : smooth s) : ContDiff ℝ 2 (byZero x.val) :=
  (show ContDiff ℝ ∞ (byZero x.val) from x.prop).of_le (WithTop.coe_le_coe.mpr le_top)

private def functional {g : ℂ → ℝ} (hi : LocallyIntegrableOn g s) :
    smooth s →ₗ[ℝ] ℝ where
  toFun x := (∫ z, g z * Δ (byZero x.val) z) / (2 * π)
  map_add' x y := by
    have hx (x : smooth s) : Integrable fun z ↦ g z * Δ (byZero x.val) z :=
      integrable_test hi x.prop (byZero_compact _).1 (byZero_compact _).2
    have e (z : ℂ) := (cont x).contDiffAt (x := z) |>.laplacian_add (cont y).contDiffAt
    simp_rw [Submodule.coe_add, map_add, e, mul_add]
    rw [integral_add (hx _) (hx _), add_div]
  map_smul' c x := by
    have e (z : ℂ) : g z * Δ (byZero (c • x).val) z = c * (g z * Δ (byZero x.val) z) := by
      rw [mul_left_comm, Submodule.coe_smul_of_tower, map_smul]
      congr 1
      exact laplacian_smul c (cont x).contDiffAt
    simp_rw [e]
    rw [integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

private lemma compact_pre {K : Set ℂ} (hc : IsCompact K) (hs : K ⊆ s) :
    IsCompact ((↑) ⁻¹' K : Set s) := by
  rw [Topology.IsInducing.isCompact_iff Topology.IsEmbedding.subtypeVal.isInducing,
    image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left hs]
  exact hc

private lemma smooth_of (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ s) :
    ∃ x : smooth s, byZero x.val = φ ∧ ∀ z : s, x.val z = φ z := by
  let y : C_c(s, ℝ) := ⟨⟨fun z ↦ φ z, hc.continuous.comp continuous_subtype_val⟩,
    .of_support_subset_isCompact (compact_pre hk hs) (fun _ h ↦ subset_tsupport φ h)⟩
  have e : byZero y = φ := by
    ext z
    by_cases hz : z ∈ s
    · exact _root_.dite_eq_left hz
    rw [show byZero y z = 0 from _root_.dite_eq_right hz]
    exact (not_ne_iff.mp (fun h ↦ hz (hs (subset_tsupport φ h)))).symm
  exact ⟨⟨y, show ContDiff ℝ ∞ (byZero y) from e.symm ▸ hc⟩, e, fun _ ↦ rfl⟩

private lemma dense (hs : IsOpen s) (y : C_c(s, ℝ)) : ∃ x : smooth s, 0 ≤ x.val + y := by
  have hk := y.hasCompactSupport
  obtain ⟨L,hL,hi,hLs⟩ := exists_compact_between (hk.image continuous_subtype_val) hs
    (image_subset_iff.mpr fun z _ ↦ z.prop)
  obtain ⟨φ,hsupp,hφ,hn⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  have ht : tsupport φ ⊆ L := closure_minimal (hsupp ▸ interior_subset) hL.isClosed
  obtain ⟨x,-,hx⟩ := smooth_of hφ (hL.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hLs)
  have hp (z : s) (hz : z ∈ tsupport y) : x.val z ≠ 0 := by
    rw [hx]
    exact show (z : ℂ) ∈ Function.support φ from hsupp ▸ hi ⟨_,hz,rfl⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (y.continuous.continuousOn.div x.val.continuous.continuousOn hp)
  refine ⟨|C| • x, fun z ↦ ?_⟩
  change 0 ≤ |C| * x.val z + y z
  have hn' : 0 ≤ x.val z := hx z ▸ (hn (mem_range_self _)).1
  by_cases hz : y z = 0
  · rw [hz, add_zero]; exact mul_nonneg (abs_nonneg _) hn'
  have hz' := subset_tsupport y hz
  rw [← neg_le_iff_add_nonneg, ← div_le_iff₀ (hn'.lt_of_ne (hp z hz').symm), neg_div]
  exact (neg_le_abs _).trans ((hC z hz').trans (le_abs_self _))

lemma Proper.exists_riesz (hf : Proper f s) : ∃ ν, Riesz f s ν := by
  have hi := hf.locallyIntegrableOn
  have hp (x : smooth s) (hx : 0 ≤ x.val) : 0 ≤ functional hi x := by
    refine div_nonneg (hf.lap_pos (cont x) (byZero_compact _).1 (byZero_compact _).2 ?_)
      (by positivity)
    intro z
    simp only [byZero, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split
    · exact hx _
    · exact le_rfl
  let cone : PointedCone ℝ C_c(s, ℝ) :=
    { carrier := {x | 0 ≤ x}
      zero_mem' := by simp
      add_mem' := by simp only [_root_.Set.mem_ofPred_eq]; exact fun hx hy ↦ add_nonneg hx hy
      smul_mem' := fun ⟨_,hc⟩ _ hx z ↦ mul_nonneg hc (hx z) }
  obtain ⟨L, he, hL⟩ := riesz_extension cone ⟨_, functional hi⟩ hp (dense hf.isOpen)
  let Λ := PositiveLinearMap.mk L fun a b hab ↦
    sub_nonneg.mp ((L.map_sub _ _).le.trans' (hL _ (sub_nonneg.mpr hab)))
  have := hf.isOpen.locallyCompactSpace
  refine ⟨(RealRMK.rieszMeasure Λ).map Subtype.val, hf, hf.isOpen, hi, .ofMeasure ?_, ?_⟩
  · intro K hk hks
    rw [Measure.map_apply measurable_subtype_coe hk.measurableSet]
    exact (compact_pre hk hks).measure_lt_top
  intro φ hc hk hks
  obtain ⟨x,rfl,hx⟩ := smooth_of hc hk hks
  rw [Mass.integral_ofMeasure, mul_comm, ← div_eq_iff (by positivity : 2 * π ≠ 0),
    integral_map_of_stronglyMeasurable measurable_subtype_coe
      hc.continuous.stronglyMeasurable]
  simp_rw [← hx]
  exact ((RealRMK.integral_rieszMeasure Λ x.val).trans (he x)).symm

lemma Riesz.mono {ν : Measure ℂ} (hf : Riesz f s ν) {t : Set ℂ}
    (ht : IsOpen t) (h : t ⊆ s) : Riesz f t ν :=
  ⟨hf.toProper.mono ht h, hf.curv.mono ht h⟩

lemma Riesz.finite {ν : Measure ℂ} (hf : Riesz f s ν) {K : Set ℂ}
    (hk : IsCompact K) (hks : K ⊆ s) : ν K < ⊤ :=
  hf.curv.finite.pos hk hks

lemma Riesz.congr {ν : Measure ℂ} (hf : Riesz f s ν) {g : ℂ → EReal} (e : EqOn f g s) :
    Riesz g s ν :=
  ⟨hf.toProper.congr e, hf.curv.congr
    ((ae_restrict_mem hf.isOpen.measurableSet).mono fun _ hz ↦ congrArg EReal.toReal (e hz))⟩

end Local

namespace Subharmonic

variable {f : ℂ → EReal}

lemma Impl.hasCurvature (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    HasCurvature (fun z ↦ (f z).toReal) (.ofMeasure (riesz f)) := by
  obtain ⟨ν,hν⟩ := (hf.proper h).exists_riesz
  have he : ∃ μ, HasCurvature (fun z ↦ (f z).toReal) (.ofMeasure μ) := ⟨ν,hν.curv⟩
  rw [riesz, _root_.dite_eq_left he]
  exact he.choose_spec

lemma riesz_univ (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    Local.Riesz f univ (riesz f) :=
  ⟨hf.proper h, Impl.hasCurvature hf h⟩

end Subharmonic

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer

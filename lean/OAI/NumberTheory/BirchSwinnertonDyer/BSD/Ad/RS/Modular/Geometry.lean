module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Lip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Half-plane geometry

SL actions, pullback of area via charts, area of strips,
and comparison of Dirichlet measure with area.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Modular
open scoped UpperHalfPlane MatrixGroups
open UpperHalfPlane

lemma chart_mem {z : ℂ} : z ∈ chart.source ↔ 0 < z.im := by simp

lemma chart_coe (z : ℍ) : chart (z:ℂ) = z := chart.right_inv trivial

lemma coe_chart_apply {z : ℂ} (hz : 0 < z.im) : (chart z : ℂ) = z :=
  chart.left_inv (chart_mem.mpr hz)

section SL
variable {A : Type*} [CommRing A] [Algebra A ℝ]

theorem holAt_SL (g : SL(2,A)) (z : ℍ) : HolAt (g • ·) z := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  have hG : 0 < G.val.det := by
    change 0 < G.det.val; rw [show G.det = 1 from g.det_mapGL]; exact one_pos
  have hh : HolAt (fun w : ℂ ↦ ((g • chart w : ℍ) : ℂ)) z :=
    holAt_complex.mpr (analyticAt_smul hG z)
  have h := hh.comp (chart.symm.holAt (show z ∈ chart.target from trivial))
  simp only [Function.comp_def, chart_coe] at h
  have h' := (chart.holAt (chart_mem.mpr (im_pos (g • z)))).comp (f:= fun x ↦ ((g • x : ℍ) : ℂ)) h
  simpa only [Function.comp_def, chart_coe] using h'

theorem étAt_SL (g : SL(2,A)) (z : ℍ) : ÉtAt (g • ·) z :=
  (holAt_SL g z).étAt (holAt_SL g⁻¹ _) (.of_forall (inv_smul_smul g)) (.of_forall (smul_inv_smul g))

theorem measurePreserving_SL (g : SL(2,A)) : MeasurePreserving (fun z : ℍ ↦ g • z) :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume
theorem isometry_SL (g : SL(2,A)) : Isometry (fun z : ℍ ↦ g • z) :=
  isometry_smul ℍ (Matrix.SpecialLinearGroup.map (algebraMap A ℝ) g)
end SL

theorem measEmbedding_SL {A : Type*} [CommRing A] [Algebra A ℝ]
    (g : SL(2,A)) : MeasurableEmbedding (fun z : ℍ ↦ g • z) :=
  (isometry_SL g).isClosedEmbedding.measurableEmbedding

/-- Area integration in the global coordinate. -/
theorem lintegral_coe {s : Set ℍ} (hs : MeasurableSet s) (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in s, F z = ∫⁻ z in UpperHalfPlane.coe '' s,
      ENNReal.ofReal ((z.im ^ 2)⁻¹) * F (chart z) := by
  have hm := measurableEmbedding_coe
  have hp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨hm.measurable, hm.map_comap _⟩
  rw [volume_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ _ _ hs,
    ← inter_eq_self_of_subset_left (image_subset_range _ s), ← Measure.restrict_restrict
      (hm.measurableSet_image.mpr hs), ← hp.setLIntegral_comp_emb hm]
  · refine lintegral_congr fun z ↦ ?_
    rw [Pi.mul_apply, chart_coe, ← ENNReal.ofReal_coe_nnreal]
    simp [← inv_pow]
  · exact .of_forall fun _ ↦ ENNReal.coe_lt_top
  · fun_prop

variable {s : Set ℂ}

theorem lintegral_chart (hs : MeasurableSet s) (hp : s ⊆ chart.source) (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in chart '' s, F z = ∫⁻ z in s, ENNReal.ofReal ((z.im ^ 2)⁻¹) * F (chart z) := by
  rw [lintegral_coe (chart.measurable_image hs hp), image_image,
    EqOn.image_eq (show EqOn (fun x ↦ (chart x : ℂ)) id s from fun x hx ↦ coe_chart_apply (chart_mem.mp (hp hx))), image_id]

theorem lintegral_patch (c : Chart ℍ) (hs : MeasurableSet s) (hc : s ⊆ c.source)
    (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in c '' s, F z = ∫⁻ z in s,
      ENNReal.ofReal (‖deriv (UpperHalfPlane.coe ∘ c) z‖ ^ 2 / (c z).im ^ 2) * F (c z) := by
  have hc' : s ⊆ (c.trans chart.symm).source := fun x hx ↦ ⟨hc hx, trivial⟩
  rw [lintegral_coe (c.measurable_image hs hc), image_image]
  change ∫⁻ z in (c.trans chart.symm) '' s, _ = _
  rw [lintegral_patch_image _ hs hc']
  simp_rw [Patch.coe_trans, coe_chart_symm, Function.comp_apply, chart_coe,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_inv]
  rfl

theorem area_coe {s : Set ℍ} (hs : MeasurableSet s) :
    volume s = ∫⁻ z in UpperHalfPlane.coe '' s, ENNReal.ofReal ((z.im ^ 2)⁻¹) := by
  simpa using lintegral_coe hs (fun _ ↦ 1)

theorem area_neglect {s : Set ℍ} (hs : MeasurableSet s) :
    volume s = 0 ↔ volume (UpperHalfPlane.coe '' s) = 0 := by
  rw [area_coe hs, setLIntegral_eq_zero_iff (measurableEmbedding_coe.measurableSet_image.mpr hs) (by fun_prop), ← compl_mem_ae_iff]
  apply eventually_congr (.of_forall ?_)
  intro z
  refine ⟨?_, fun h h' ↦ (h h').elim⟩
  rintro h ⟨x,hx,rfl⟩
  have hx' : 0 < (x:ℂ).im := x.im_pos
  exact (by positivity : ENNReal.ofReal (((x:ℂ).im ^ 2)⁻¹) ≠ 0) (h ⟨x,hx,rfl⟩)

instance : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  constructor
  intro s hs hne
  rw [Ne, area_neglect hs.measurableSet]
  exact ((isOpenEmbedding_coe.isOpenMap _ hs).measure_pos _ (hne.image _)).ne'

variable {M : Type*} [MetricSpace M] {f : ℍ → M}

/-- Every Dirichlet measure is absolutely continuous. -/
theorem dir_ac_area (f : ℍ → M) : (dir M).mass f ≪ volume := by
  intro t ht
  obtain ⟨s,hsub,hs,hn⟩ := exists_measurable_superset_of_null ht
  apply measure_mono_null hsub
  rw [area_neglect hs] at hn
  rw [← show chart '' (UpperHalfPlane.coe '' s) = s by simp only [image_image, chart_coe, image_id'],
    (dir M).patch chart f (measurableEmbedding_coe.measurableSet_image.mpr hs) ?_]
  · exact dir_ac _ hn
  · rintro _ ⟨x,-,rfl⟩
    exact chart_mem.mpr x.im_pos

/-- Local form allowing a bound on open subsets. -/
theorem dir_le_area_on {s : Set ℍ} (hs : MeasurableSet s) (hf : ∀ z ∈ s, NiceAt f z)
    {L : ℝ≥0} (h : ∀ z ∈ s, ∀ᶠ w in 𝓝 z, dist (f w) (f z) ≤ L * dist w z) :
    (dir M).mass f s ≤ L ^ 2 * volume s := by
  let t := UpperHalfPlane.coe '' s
  have ht : MeasurableSet t := measurableEmbedding_coe.measurableSet_image.mpr hs
  have ht' : chart '' t = s := by simp only [t, image_image, chart_coe, image_id']
  have hp : t ⊆ chart.source := by rintro _ ⟨x,-,rfl⟩; exact chart_mem.mpr x.im_pos
  have hl (z) (hz : z ∈ t) := (niceAt_chart chart (hp hz)).mp
    (hf _ (ht' ▸ mem_image_of_mem chart hz))

  rw [area_coe hs, ← lintegral_const_mul _ (by fun_prop)]
  change _ ≤ ∫⁻ z in t, _
  rw [← ht', (dir M).patch _ _ ht hp, dir_mass ht hl]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem ht, ae_hasSpeed_of_lip hl] with z hz hd
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    NNReal.coe_pow, ← inv_pow, ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hz' := chart_mem.mp (hp hz)
  refine ge_of_tendsto (show Tendsto (fun a : ℝ ↦ (L * a⁻¹)^2) (𝓝[<] z.im) _ from
    (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.inv₀ hz'.ne')).pow 2) ?_
  filter_upwards [Ioo_mem_nhdsLT hz'] with a ha
  refine hd.dir_bound ?_
  filter_upwards [(chart.continuousAt (hp hz)).eventually (h _ (ht' ▸ mem_image_of_mem chart hz)),
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds ha.2)] with w hw hw'
  apply hw.trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((dist_le_dist_coe_div_sqrt ..).trans ?_) L.coe_nonneg
  change dist ((chart w : ℍ) : ℂ) (chart z : ℂ) / Real.sqrt (((chart w : ℍ) : ℂ).im * (chart z : ℂ).im) ≤ _
  rw [coe_chart_apply (ha.1.trans hw'), coe_chart_apply hz', ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left dist_nonneg ha.1 (Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul_of_nonneg (le_of_lt hw') ha.2.le ha.1.le hz'.le))

theorem dir_le_area {L : ℝ≥0} (hf : LipschitzWith L f) :
    (dir M).mass f ≤ (L : ℝ≥0∞) ^ 2 • volume :=
  Measure.le_iff.mpr fun _ hs ↦ dir_le_area_on hs (fun _ _ ↦ niceAt_iff_lipAt.mpr hf.lipAt)
    (fun _ _ ↦ .of_forall fun _ ↦ hf.dist_le_mul _ _)

lemma lintegral_inv_sq {h : ℝ} (hh : 0 < h) :
    ∫⁻ y in Ioi h, ENNReal.ofReal ((y ^ 2)⁻¹) = ENNReal.ofReal (h⁻¹) := by
  have hlt : (-2 : ℝ) < -1 := by norm_num
  rw [show (fun y : ℝ ↦ ENNReal.ofReal ((y ^ 2)⁻¹)) = (fun y ↦ ENNReal.ofReal (y ^ (-2:ℝ))) by
        ext y; rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hh) ?_,
    integral_Ioi_rpow_of_lt hlt hh]
  · norm_num [Real.rpow_neg hh.le]
  · exact .of_forall fun y ↦ by change 0 ≤ _; norm_num; positivity

lemma area_strip (w : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ z : ℂ in {z | h < z.im ∧ z.re ∈ Ico 0 w}, ENNReal.ofReal ((z.im ^ 2)⁻¹) =
      ENNReal.ofReal (w / h) := by
  rw [show {z : ℂ | h < z.im ∧ z.re ∈ Ico 0 w} =
      Complex.measurableEquivRealProd ⁻¹' (Ico 0 w ×ˢ Ioi h) from Set.ext fun _ ↦ and_comm]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun p ↦ ENNReal.ofReal ((p.2 ^ 2)⁻¹)) _).trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp_rw [lintegral_inv_sq hh]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul]

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Tiles
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrals in rectangular coordinates
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

def xy (z : ℍ) : ℝ × ℝ := (z.re,z.im)

theorem xy_embedding : MeasurableEmbedding xy :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp measurableEmbedding_coe

def flat := volume.comap UpperHalfPlane.coe

theorem xy_map (s : Set ℍ) :
    (flat.restrict s).map xy = volume.restrict (xy '' s) := by
  have h : MeasurePreserving UpperHalfPlane.coe flat (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  have v := h.restrict_image_emb measurableEmbedding_coe s
  rw [Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
    inter_eq_left.mpr (image_subset_range ..)] at v
  have m := ((Complex.volume_preserving_equiv_real_prod.restrict_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding _).comp v).map_eq
  rw [image_image] at m
  exact m

def wash (z : ℍ) : NNReal := (1 / NNReal.mk z.im z.im_pos.le)^2

theorem wash_meas : Measurable wash :=
  by
    have h : Measurable (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
      (continuous_im.subtype_mk _).measurable
    exact (measurable_const.div h).pow_const _

theorem restrict_wash (s : Set ℍ) :
    volume.restrict s = (flat.restrict s).withDensity (fun z => wash z) := by
  rw [UpperHalfPlane.volume_def,restrict_withDensity']
  rfl

def spread (f : ℍ → ℂ) (w : ℝ × ℝ) : ℂ :=
  f (pt w.1 w.2) / (w.2 : ℂ)^2

theorem spread_xy (f : ℍ → ℂ) (z : ℍ) :
    spread f (xy z) = wash z • f z := by
  have e : pt z.re z.im = z := UpperHalfPlane.ext (by
    rw [coe_pt _ z.im_pos,mul_comm]
    exact Complex.re_add_im _)
  simp [spread, xy, wash, e, NNReal.smul_def, Complex.real_smul]
  ring

theorem xy_integral (s : Set ℍ) (f : ℍ → ℂ) :
    ∫ z in s, f z = ∫ w in xy '' s, spread f w := by
  rw [restrict_wash, integral_withDensity_eq_integral_smul wash_meas,
    ← xy_map, xy_embedding.integral_map]
  simp_rw [spread_xy]

theorem xy_integrable (s : Set ℍ) (f : ℍ → ℂ) :
    IntegrableOn f s ↔ IntegrableOn (spread f) (xy '' s) := by
  rw [IntegrableOn,restrict_wash, integrable_withDensity_iff_integrable_smul wash_meas,
    IntegrableOn, ← xy_map, xy_embedding.integrable_map_iff]
  simp_rw [Function.comp_def,spread_xy]

variable {f : ℍ → ℂ} {x t T U : ℝ}

private theorem rect {s : Set ℍ} {h v : Set ℝ} (hs : xy '' s = h ×ˢ v)
    (hh : h = Icc left right ∨ h = Ioc left right)
    (hf : IntegrableOn f s) :
    ∫ z in s, f z = ∫ t in v, band t f / (t : ℂ)^2 := by
  rw [xy_integral]
  have k := (xy_integrable _ _).mp hf
  rw [IntegrableOn] at k
  rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict] at k ⊢
  rw [integral_prod_symm _ k]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rcases hh with rfl|rfl
  · rw [integral_Icc_eq_integral_Ioc,band_eq,← integral_div]
    rfl
  · rw [band_eq,← integral_div]
    rfl

theorem xy_pt (x : ℝ) (ht : 0 < t) : xy (pt x t) = (x,t) :=
  Prod.ext (pt_re x ht) (pt_im x ht)

theorem xy_stripe : xy '' stripe = Ioc left right ×ˢ Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz,z.im_pos⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨pt x t, show (pt x t).re ∈ Ioc left right by rw [pt_re x ht]; exact hx, xy_pt x ht⟩

theorem integral_stripe (hf : IntegrableOn f stripe) :
    ∫ z in stripe, f z = ∫ t : ℝ in Ioi 0, band t f / (t : ℂ)^2 :=
  rect xy_stripe (.inr rfl) hf

def arch (x : ℝ) : ℝ := Real.sqrt (1-x^2)

theorem arch_rad (hx : x ∈ Icc left right) : 0 < 1-x^2 := by
  change -(1/2) ≤ x ∧ x ≤ 1/2 at hx
  nlinarith

theorem arch_pos (hx : x ∈ Icc left right) : 0 < arch x :=
  Real.sqrt_pos.mpr (arch_rad hx)

theorem arch_sq (hx : x ∈ Icc left right) : arch x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (arch_rad hx).le

theorem arch_le_one (hx : x ∈ Icc left right) : arch x ≤ 1 := by
  nlinarith [arch_sq hx]

theorem arch_cont : Continuous arch := by unfold arch; fun_prop

theorem tile_mem_iff (z : ℍ) :
    z ∈ tile T ↔ z.re ∈ Icc left right ∧ z.im ∈ Icc (arch z.re) T := by
  change (1 ≤ Complex.normSq z ∧ |z.re| ≤ 1/2) ∧ z.im ≤ T ↔ _
  rw [Complex.normSq_apply, coe_re, coe_im]
  constructor
  · rintro ⟨⟨hn,h⟩,ht⟩
    have hx : z.re ∈ Icc left right := abs_le.mp h
    exact ⟨hx,by nlinarith [arch_sq hx, z.im_pos],ht⟩
  · rintro ⟨hx,h,ht⟩
    exact ⟨⟨by nlinarith [arch_sq hx, arch_pos hx], abs_le.mpr hx⟩,ht⟩

theorem xy_tile (x t : ℝ) :
    (x,t) ∈ xy '' tile T ↔ x ∈ Icc left right ∧ t ∈ Icc (arch x) T := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (tile_mem_iff z).mp hz
  · rintro ⟨hx,ht⟩
    have hp := (arch_pos hx).trans_le ht.1
    refine ⟨_, ?_, xy_pt x hp⟩
    rw [tile_mem_iff, pt_re _ hp, pt_im _ hp]
    exact ⟨hx,ht⟩

theorem tile_mono : Monotone tile :=
  fun _ _ h _ hz => ⟨hz.1,hz.2.trans h⟩

theorem trunc_diff (hf : Continuous f) (hT : 1 ≤ T) (h : T ≤ U) :
    trunc U f - trunc T f =
      ∫ t in T..U, band t (chorus 0 f) / (t : ℂ)^2 := by
  have hint := (chorus_cont hf 0).continuousOn.integrableOn_compact
    (μ := volume) (tile_compact U)
  rw [trunc_eq hf,trunc_eq hf,
    ← setIntegral_sdiff (tile_compact T).measurableSet hint (tile_mono h),
    intervalIntegral.integral_of_le h]
  apply rect _ (.inl rfl) (hint.mono_set sdiff_subset)
  rw [Set.image_sdiff xy_embedding.injective]
  ext ⟨x,t⟩
  rw [Set.mem_sdiff,xy_tile,xy_tile]
  constructor
  · rintro ⟨⟨hx,a,b⟩,hn⟩
    exact ⟨hx,lt_of_not_ge (fun e => hn ⟨hx,a,e⟩),b⟩
  · rintro ⟨hx,a,b⟩
    exact ⟨⟨hx, (arch_le_one hx).trans (hT.trans a.le), b⟩, fun h => a.not_ge h.2.2⟩

theorem tile_integral (hf : Continuous f) (hT : 1 ≤ T) :
    ∫ z in tile T, f z =
      ∫ x in left..right, ∫ t in arch x..T, f (pt x t) / (t : ℂ)^2 := by
  classical
  rw [xy_integral]
  have hk := (xy_integrable (tile T) f).mp
    (hf.continuousOn.integrableOn_compact (tile_compact T))
  have hs := xy_embedding.measurableSet_image.mpr (tile_compact T).measurableSet
  rw [← integral_indicator hs, Measure.volume_eq_prod,
    integral_prod _ (hk.integrable_indicator hs),
    intervalIntegral.integral_of_le left_le,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc left right
  · simp only [indicator_of_mem hx]
    rw [intervalIntegral.integral_of_le ((arch_le_one hx).trans hT),
      ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    simp only [Set.indicator,xy_tile,hx,true_and,spread]
  · simp only [Set.indicator,xy_tile,hx,false_and,↓reduceIte, integral_zero]

theorem integrableOn_stripe (hf : Continuous f)
    (hb : ∃ C, ∀ z : ℍ, ‖f z‖ ≤ C * min (z.im^2) 1) :
    IntegrableOn f stripe := by
  obtain ⟨C,hC⟩ := hb
  rw [xy_integrable,xy_stripe]
  have h : IntegrableOn (fun w : ℝ × ℝ => (2 * |C|) * (1+w.2^2)⁻¹)
      (Ioc left right ×ˢ Ioi 0) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact ((integrable_inv_one_add_sq.const_mul _).restrict).comp_snd _
  have ms := (measurableSet_Ioc (a := left) (b := right)).prod
    (measurableSet_Ioi (a := (0:ℝ)))
  have cs : ContinuousOn (spread f) (Ioc left right ×ˢ Ioi 0) := by
    intro w hw
    have ht : 0 < w.2 := hw.2
    exact ((hf.continuousAt.comp (pt_cont continuous_fst.continuousAt
      continuous_snd.continuousAt ht)).div
      ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow _)
      (pow_ne_zero _ (by rw [Function.comp_apply]; exact_mod_cast ht.ne'))).continuousWithinAt
  refine h.integrable.mono' (cs.aestronglyMeasurable ms) ?_
  filter_upwards [ae_restrict_mem ms] with w hw
  have ht : 0 < w.2 := hw.2
  simp only [spread,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have hf0 := hC (pt w.1 w.2)
  rw [pt_im _ ht] at hf0
  have a := hf0.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have b := a.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
  have c := a.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_right c (sq_nonneg w.2)]

open ModularGroup (fd fdo)

theorem ae_inner : ∀ᵐ z : ℍ, z ∈ fd → z ∈ fdo := by
  have few (r : ℝ) : ∀ᵐ x, x ≠ r := by
    rw [ae_iff]
    simp
  have h : ∀ᵐ w : ℝ × ℝ, w.1 ≠ left ∧ w.1 ≠ right ∧ w.2 ≠ arch w.1 := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae]
    · filter_upwards [few left,few right] with x hx hx'
      filter_upwards [few (arch x)] with y hy using ⟨hx,hx',hy⟩
    · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
          (measurableSet_eq_fun measurable_snd (arch_cont.measurable.comp measurable_fst)).compl)
  have q : Measure.QuasiMeasurePreserving xy flat volume := by
    refine ⟨xy_embedding.measurable, Measure.absolutelyContinuous_of_le ?_⟩
    rw [← Measure.restrict_univ (μ := flat), xy_map]
    exact Measure.restrict_le_self
  have ac : volume ≪ flat := by
    rw [UpperHalfPlane.volume_def]; exact withDensity_absolutelyContinuous _ _
  apply ac.ae_le
  filter_upwards [q.ae h] with z hz fd_z
  obtain ⟨hx,a,_⟩ := (tile_mem_iff z).mp ⟨fd_z, le_refl _⟩
  refine ⟨?_,abs_lt.mpr ⟨hx.1.lt_of_ne (Ne.symm hz.1),hx.2.lt_of_ne hz.2.1⟩⟩
  rw [Complex.normSq_apply,coe_re,coe_im]
  have v := a.lt_of_ne (Ne.symm hz.2.2)
  nlinarith [arch_pos hx, arch_sq hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

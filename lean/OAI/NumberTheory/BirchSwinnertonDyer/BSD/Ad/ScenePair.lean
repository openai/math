module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost.Boost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive.API

/-!
# Constant-density measures

For homogeneous orbit fields, convert pointwise density in one chart to
a measure formula by invariance.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.Ad.Even

open RS
open MeasureTheory Set Metric _root_.Filter Filter Topology
open scoped NNReal ENNReal UpperHalfPlane

section Uniform

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

@[expose] public def Level (μ : Measure X) : Prop :=
  ∀ x y : X, ∀ r, μ (closedBall x r) = μ (closedBall y r)

lemma move (hm : Level μ) (hn : Level ν) {s : Set X} (hs : MeasurableSet s)
    (p : X) (r : ℝ) :
    ν (closedBall p r) * μ s ≤ μ (closedBall p r) * ν (cthickening r s) := by
  let t := cthickening r s
  let d : Set (X × X) := {z | dist z.1 z.2 ≤ r}
  have hd : MeasurableSet d :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  apply le_trans (b := ((μ.restrict s).prod (ν.restrict t)) d)
  · rw [← setLIntegral_const, Measure.prod_apply hd]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    have he : Prod.mk x ⁻¹' d = closedBall x r := by
      ext y; change dist x y ≤ r ↔ _; rw [mem_closedBall, dist_comm]
    rw [hn p x, he, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.mpr (closedBall_subset_cthickening hx r)]
  · rw [← setLIntegral_const, Measure.prod_apply_symm hd]
    refine lintegral_mono fun x => ?_
    change μ.restrict s (closedBall x r) ≤ _
    rw [hm p x]
    exact Measure.restrict_le_self _

variable [Nonempty X] [ν.IsOpenPosMeasure]

lemma product_le (hm : Level μ) (hn : Level ν) {s t : Set X}
    (hs : IsCompact s) (ht : IsCompact t) :
    μ s * ν t ≤ μ t * ν s := by
  have h : Tendsto (fun r => μ (cthickening r t) * ν (cthickening r s)) (𝓝 0)
      (𝓝 (μ t * ν s)) :=
    ENNReal.Tendsto.mul (tendsto_measure_cthickening_of_isCompact ht)
      (.inr hs.measure_lt_top.ne)
      (tendsto_measure_cthickening_of_isCompact hs)
      (.inr ht.measure_lt_top.ne)
  apply ge_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  let p : X := Classical.ofNonempty
  apply (ENNReal.mul_le_mul_iff_right (measure_closedBall_pos ν p hr).ne'
    measure_closedBall_lt_top.ne).mp
  rw [← mul_assoc, ← mul_assoc _ (μ (cthickening r t))]
  exact (mul_le_mul_left (move hm hn hs.measurableSet p r) _).trans (by
    rw [mul_right_comm]
    exact mul_le_mul_left (move hn hm ht.measurableSet p r) _)

public lemma Level.uniform (hm : Level μ) (hn : Level ν) :
    ∃ c : ℝ≥0, μ = c • ν := by
  let b := closedBall (Classical.ofNonempty : X) 1
  let c := μ b / ν b
  have vp : 0 < ν b := measure_closedBall_pos ν _ zero_lt_one
  have vf : ν b ≠ ∞ := measure_closedBall_lt_top.ne
  have cf : c ≠ ∞ := ENNReal.div_ne_top measure_closedBall_lt_top.ne vp.ne'
  refine ⟨c.toNNReal, ?_⟩
  ext s hs
  rw [hs.measure_eq_iSup_isCompact, hs.measure_eq_iSup_isCompact (c.toNNReal • ν)]
  refine iSup_congr fun t => iSup_congr fun _ => iSup_congr fun ht => ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal cf]
  have hb := isCompact_closedBall (Classical.ofNonempty : X) 1
  dsimp [c]
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.eq_div_iff vp.ne' vf, mul_comm]
  exact (product_le hm hn ht hb).antisymm (product_le hm hn hb ht)

end Uniform

namespace Plane

public lemma homogeneous {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    (h : ∀ z, ∀ s, MeasurableSet s → μ ((· + z) '' s) = μ s)
    {z : ℂ} {a : ℝ} (ha : HasDensityAt μ z a) :
    μ = ENNReal.ofReal a • volume := by
  have hm : Level μ := by
    intro x y r
    rw [← h (y-x) _ measurableSet_closedBall]
    have e := (IsometryEquiv.addRight (y-x)).image_closedBall x r
    change (· + (y-x)) '' _ = closedBall (x+(y-x)) _ at e
    rw [e, show x+(y-x)=y by abel]
  have hn : Level (volume : Measure ℂ) := by
    intro x y r
    rcases le_or_gt 0 r with hr|hr
    · rw [Measure.addHaar_closedBall _ _ hr, Measure.addHaar_closedBall _ _ hr]
    · simp [closedBall_eq_empty.mpr hr]
  obtain ⟨c,hc⟩ := hm.uniform hn
  have hcf : ENNReal.ofReal a = ↑c := by
    apply tendsto_nhds_unique ha.tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_div_cancel_right]
    · exact (measure_closedBall_pos _ _ hr).ne'
    · exact measure_closedBall_lt_top.ne
  rw [hcf]
  exact hc

end Plane

namespace Hyp
open scoped MatrixGroups

public lemma positive : (volume : Measure ℍ).IsOpenPosMeasure := by
  rw [UpperHalfPlane.volume_def]
  let : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap _ UpperHalfPlane.isOpenEmbedding_coe
  constructor
  intro s ho he
  apply ne_of_gt
  rw [withDensity_apply _ ho.measurableSet, setLIntegral_pos_iff]
  · rw [inter_eq_right.mpr]
    · exact ho.measure_pos _ he
    · intro z _
      rw [Function.mem_support]
      have : (⟨z.im,z.im_pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
      exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero this))
  · fun_prop

lemma level {μ : Measure ℍ}
    (h : ∀ g : SL(2,ℝ), ∀ s, MeasurableSet s → μ ((g • ·) '' s) = μ s) :
    Level μ := by
  intro x y r
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) x y
  rw [← h g _ measurableSet_closedBall]
  exact congrArg μ ((IsometryEquiv.constSMul g).image_closedBall x r)

lemma vlevel : Level (volume : Measure ℍ) :=
  level fun g s _ => measure_smul _ (g : GL (Fin 2) ℝ) s

lemma small {z : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall z r ⊆ s := by
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [Ioc_mem_nhdsGT hd] with r hr using
    ⟨hr.1,(closedBall_subset_closedBall hr.2).trans hs⟩

lemma avg {z : ℂ} {f : ℂ → ℝ≥0∞} (hc : ContinuousAt f z) :
    Tendsto (fun r => (∫⁻ w in closedBall z r, f w) / volume (closedBall z r))
      (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,ab,hb⟩ := exists_between ha
    filter_upwards [small (hc.tendsto (Ioi_mem_nhds hb))] with r hr
    apply ab.trans_le
    rw [ENNReal.le_div_iff_mul_le (.inl (measure_closedBall_pos _ _ hr.1).ne')
      (.inl measure_closedBall_lt_top.ne), ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun _ h => le_of_lt (hr.2 h)
  · intro a ha
    obtain ⟨b,hb,ba⟩ := exists_between ha
    filter_upwards [small (hc.tendsto (Iio_mem_nhds hb))] with r hr
    apply lt_of_le_of_lt _ ba
    rw [ENNReal.div_le_iff (measure_closedBall_pos _ _ hr.1).ne' measure_closedBall_lt_top.ne,
      ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun _ h => le_of_lt (hr.2 h)

open Modular

lemma mem : Complex.I ∈ chart.source := by simp

lemma chart_vol :
    Tendsto (fun r =>
        volume (chart '' closedBall Complex.I r) / volume (closedBall Complex.I r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let f : ℂ → ℝ≥0∞ := fun z => ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)
  have hc : ContinuousAt f Complex.I := by
    unfold f
    fun_prop (disch := simp)
  have h : f Complex.I = 1 := by simp [f]
  rw [← h]
  apply (avg hc).congr'
  filter_upwards [small (chart.open_source.mem_nhds mem)] with r hr
  rw [UpperHalfPlane.volume_eq_lintegral, image_image,
    show (fun x => (chart x : ℂ)) '' closedBall Complex.I r = closedBall Complex.I r by
      exact (image_congr (g := id) fun x hx => chart.left_inv (hr.2 hx)).trans (image_id _)]

variable {M : Type*} [PseudoMetricSpace M]

public lemma homogeneous (c : Charge M) (f : ℍ → M) [IsLocallyFiniteMeasure (c.mass f)]
    (h : ∀ g : SL(2,ℝ), ∀ s, MeasurableSet s →
      c.mass f ((g • ·) '' s) = c.mass f s)
    {a : ℝ} (ha : HasDensityAt (c.mass (f ∘ chart)) Complex.I a) :
    c.mass f = ENNReal.ofReal a • volume := by
  let := positive
  obtain ⟨b,hb⟩ := (level h).uniform vlevel
  have hb' : ENNReal.ofReal a = ↑b := by
    apply tendsto_nhds_unique ha.tendsto
    rw [← mul_one (↑b : ℝ≥0∞)]
    apply (ENNReal.Tendsto.const_mul chart_vol (.inl one_ne_zero)).congr'
    filter_upwards [small (chart.open_source.mem_nhds mem)] with r hr
    rw [← c.patch chart f measurableSet_closedBall hr.2, hb, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [hb']
  exact hb

end Hyp

end BSD.Ad.Even
end

/-!
# Pair energies

Measure formulas for charged matrix orbits.
-/

namespace BSD.Ad
noncomputable section

open RS Matrix _root_.Filter Filter Topology MeasureTheory Metric
open scoped Matrix.Norms.Operator ComplexConjugate MatrixGroups UpperHalfPlane

namespace Twin

public def u : ℂ →L[ℝ] Two := LinearMap.toContinuousLinearMap
  { toFun := fun v => single 0 1 v
    map_add' := by intros; rw [single_add]
    map_smul' := by intros; rw [smul_single]; rfl }

public lemma u_apply (z) : u z = single 0 1 z := by unfold u; simp

public def l : ℂ →L[ℝ] Two := bloom 0 1 1 - u

public lemma l_apply (z) : l z = single 1 0 (conj z) := by simp [l,bloom_apply,u_apply]

variable (s : Seminorm ℝ (ℂ →L[ℝ] Two))

lemma sq_help {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a^2 ≤ 2*b^2 + 2*c^2 := by
  linear_combination pow_le_pow_left₀ ha h 2 + sq_nonneg (b-c)

public lemma u_le :
    s u ^ 2 ≤ 2*s (bloom 0 1 1)^2 + 2*s l ^ 2 := by
  apply sq_help (apply_nonneg ..)
  simpa [l] using map_sub_le_add s (bloom 0 1 1) l

public lemma l_le :
    s l ^ 2 ≤ 2*s (bloom 0 1 1)^2 + 2*s u ^ 2 :=
  sq_help (apply_nonneg ..) (map_sub_le_add ..)

end Twin

namespace Reads
open Twin Modular

variable {X : Type*} [MetricSpace X] {c : Charge X} {F : Two → X} {K : ℝ}
    {s : Seminorm ℝ (ℂ →L[ℝ] Two)}

lemma flat (hs : Reads c F s) (hc : Scene c F K)
    (f : ℂ → Two) [IsLocallyFiniteMeasure (c.mass (F ∘ f))]
    (A : ℂ →L[ℝ] Two)
    (h : ∀ z, f z = 1 + A z) (hu : ∀ z, IsUnit (f z))
    (he : ∀ z w, f (z+w) = f z * f w) :
    c.mass (F ∘ f) = ENNReal.ofReal (s A ^ 2) • volume := by
  have htest : HasDensityAt (c.mass (F ∘ f)) 0 (s A ^ 2) := by
    rw [funext h]; exact hs.test A
  refine Even.Plane.homogeneous (fun z u hu' => ?_) htest
  let p := Patch.affine z 1 one_ne_zero
  obtain ⟨q,-,hq,hqF⟩ := hc.shift _ (hu z)
  have hp : (· + z) = (p : ℂ → ℂ) := by ext w : 1; simp [p,add_comm]
  have hfg : (F ∘ f) ∘ p = q ∘ (F ∘ f) := by
    ext w; simp [p,he,hqF _ (hu w)]
  rw [hp, c.patch p _ hu' (by simp [p]), hfg, hq]

public lemma upper_mass (hs : Reads c F s) (hc : Scene c F K)
    [IsLocallyFiniteMeasure (c.mass (F ∘ U))] :
    c.mass (F ∘ U) = ENNReal.ofReal (s u ^ 2) • volume :=
  hs.flat hc U u (by simp [u_apply,U_eq]) U_unit U_add

/-- For lower shear use a field positioned opposite upper, so on the
vertical bisector the arguments agree. -/
public lemma lower_mass (hs : Reads c F s) (hc : Scene c F K)
    [hf : IsLocallyFiniteMeasure (c.mass fun z => F (L (1 - conj z)))] :
    c.mass (fun z => F (L (1 - conj z))) = ENNReal.ofReal (s l ^ 2) • volume := by
  let f := fun z => L (-conj z)
  have hu z : IsUnit (f z) := L_unit _
  have e : c.mass (fun z => F (L (1 - conj z))) = c.mass (F ∘ f) := by
    obtain ⟨q,-,hq,hqF⟩ := hc.shift _ (L_unit 1)
    rw [← hq (F ∘ f)]
    congr 1
    ext z
    simp only [Function.comp_apply,hqF _ (hu z)]
    rw [sub_eq_add_neg,L_add]
  rw [e] at hf ⊢
  have hm := hs.flat hc f (-l) (by simp [l_apply,f,L_eq,single_neg]) hu
    (by intro z w; unfold f; rw [map_add, neg_add, L_add])
  simpa using hm

lemma boost_density (hs : Reads c F s) :
    HasDensityAt (c.mass (F ∘ Boost.frame)) Complex.I (s (bloom 0 1 1)^2 / 4) := by
  have h := hs.density _ _ Boost.smooth_frame Boost.frame_I
  have he : fderiv ℝ Boost.frame Complex.I = bloom 0 1 (Complex.I / 2) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Boost.fderiv_frame,bloom_apply]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [Boost.m]
  rw [he, hs.bloom_norm, norm_div, Complex.norm_I, Complex.norm_ofNat] at h
  convert h using 1
  ring

public lemma boost_mass (hs : Reads c F s)
    (f : ℍ → X) [IsLocallyFiniteMeasure (c.mass f)]
    (hf : ∀ z, f z = F (Boost.frame z))
    (h : ∀ g : SL(2,ℝ), ∀ s, MeasurableSet s →
      c.mass f ((g • ·) '' s) = c.mass f s) :
    c.mass f = ENNReal.ofReal (s (bloom 0 1 1)^2 / 4) • volume := by
  apply Even.Hyp.homogeneous c f h
  have he (z : ℂ) (hz : z ∈ chart.source) :
      F ∘ Boost.frame =ᶠ[𝓝 z] f ∘ chart := by
    filter_upwards [chart.open_source.mem_nhds hz] with w hw
    have : (chart w : ℂ) = w := chart.left_inv hw
    rw [Function.comp_apply,Function.comp_apply,hf,this]
  obtain ⟨ε,hε,he'⟩ := nhds_basis_closedBall.mem_iff.mp
    (chart.open_source.mem_nhds (show Complex.I ∈ chart.source by simp))
  refine ⟨hs.boost_density.1,hs.boost_density.2.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  rw [c.congr measurableSet_closedBall
    (fun z hz => he z (he' (closedBall_subset_closedBall hr.2 hz)))]

end Reads
end
end BSD.Ad

/-! Readings for primitive charges, via Orbit. -/

namespace BSD.Ad

open RS CAT Twin Metric MeasureTheory Set _root_.Filter Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate NNReal ENNReal

universe u

variable {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    {e : Primitive X} {K : ℝ}

public theorem Scene.reads {α : Type} [Fintype α] [DecidableEq α]
    {F : Matrix α α ℂ → X} (hc : Scene e.toCharge F K) :
    ∃ s, Reads e.toCharge F s := by
  obtain ⟨s,hs⟩ := e.orbit F (hc.lipAt isUnit_one) hc.shift
  exact ⟨s,⟨hs⟩⟩

namespace Reads

public lemma local_finite
    {R : Type} [MetricSpace R] [Surface R]
    [ProperSpace R] [MeasurableSpace R] [BorelSpace R]
    (e : Primitive X) {f : R → X} (hf : ∀ z, NiceAt f z) :
    IsLocallyFiniteMeasure (e.mass f) :=
  ⟨fun z => ⟨closedBall z 1, closedBall_mem_nhds _ zero_lt_one,
    e.mass_lt_top (isCompact_closedBall ..) (fun x _ => hf x)⟩⟩

lemma cheap {f : ℂ → X} {k : ℝ≥0} (hf : LipschitzWith k f)
    {a : ℝ} (hm : e.mass f = ENNReal.ofReal a • volume) :
    a ≤ 2 * k^2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_ofNat]
  let b : Set ℂ := closedBall 0 1
  have h := (e.bound f b).trans (mul_le_mul_right
    (dir_mass_bound_lip measurableSet_closedBall (fun _ _ => univ_mem) hf.lipschitzOnWith) 2)
  rw [hm,Measure.smul_apply,smul_eq_mul, ← mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos _ _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne).mp h

variable {F : Two → X} {s : Seminorm ℝ (ℂ →L[ℝ] Two)}
    (hs : Reads e.toCharge F s) (hc : Scene e.toCharge F K)
    {k k' : ℝ≥0} (hu : LipschitzWith k (F ∘ U))
    (hl : LipschitzWith k' (fun z => F (L (1-conj z))))

include hs hc hu hl

public lemma bounds (S : Set ℂ) :
    (e.mass (F ∘ U)).real S ≤
      (2*s (bloom 0 1 1)^2 + 4*k'^2) * volume.real S ∧
    (e.mass (fun z => F (L (1-conj z)))).real S ≤
      (2*s (bloom 0 1 1)^2 + 4*k^2) * volume.real S := by
  let := local_finite e (fun _ => hu.lipAt.niceAt)
  let := local_finite e (fun _ => hl.lipAt.niceAt)
  have um := hs.upper_mass hc
  have lm := hs.lower_mass hc
  rw [um,lm]
  simp only [measureReal_def, Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  constructor <;> apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  · linear_combination u_le s + 2 * cheap hl lm
  · linear_combination l_le s + 2 * cheap hu um

end Reads
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer

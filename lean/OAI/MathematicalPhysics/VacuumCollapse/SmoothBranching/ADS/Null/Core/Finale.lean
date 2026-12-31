module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Symphony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Spotlight

/-!
# Transfer of gain and core estimates

We finish the transfer of the estimates with dispersion gain
from the torus to the core. This is conditional on supplying the
torus profiles for the inputs, which will be a separate argument.

* `Seen`: compare a field with a display, with gain available
  as in `LitLevel`.
* L² transfer using pockets. Simply dominate by a small height
  plus the matching display norm. Along a tube, we can substitute
  a cheaper display.
* `Supply`: supply of profiles with the shard decomposition.
* From `Supply`, get `Seen` for tokens; similarly estimate forms.
  Localization to tag intersections is needed here (e.g. to apply
  incidence for the gain in estimating forms). This comes just
  from our comparison argument run for variants with localized
  profiles instead of the original ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed
open Years Front.Tcook
open Metric

variable [Request] [Design] [Scene]

/-! ## Heights -/

-- A rough pointwise cost for comparing a token. The error, even at
-- this height, is small: we only need it to beat a small power loss
-- from the variation in frequency here.

abbrev height (C : Cell) := C.P ^ 2 * (C.R * C.P) ^ 20
abbrev hiss [Moment] (C : Cell) := dust * height C

variable {C : Hy Cell} {H : Hy Head} {p k : Hy ℝ} {g : Prop}

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem rebate_lower (g : Prop) : √dust ≲[faint] rebate g := by
  by_cases h : g
  · unfold dust
    price [rebate_eq h]
  · ugrow [dust_scale, rebate_one h]

/-- Even with a large power loss from the frequency-radius range,
dust beats the rebate we seek. -/
theorem BasicScale.margin (hc : BasicScale C) (g : Prop) :
    Ev (0 < C.R ∧ 0 < C.P) ∧
    (1 ≺[faint] C.R * C.P) ∧
    (dust * (C.R * C.P) ^ 128 ≲[faint] rebate g) := by
  ugrow [Core.dust_scale, hc.dust_scale, hc.fast, rebate_lower g]

theorem BasicScale.hiss_lower (hc : BasicScale C) :
    1 ≲[coarse] hiss C := by
  unfold hiss height
  ugrow [Core.dust_scale, hc.fast, faint_coarse]

theorem BasicScale.point (hc : BasicScale C) (g : Prop) (hp : High C p) :
    hiss C ≲[faint] rebate g * p ^ 2 := by
  unfold hiss height
  ugrow [hc.margin g, hp.fast]

theorem BasicScale.slice_margin (hc : BasicScale C) (g : Prop) (hp : High C p) :
    √|C.R ^ 3| * |hiss C| ≲[faint] rebate g * √p := by
  unfold hiss height
  ugrow [hc.margin g, hp.fast]

theorem BasicScale.peak_margin (hc : BasicScale C) (g : Prop) (hp : High C p) :
    √(C.R) * hiss C ≲[faint] rebate g * (p * √(C.P)) := by
  unfold hiss height
  ugrow [hc.margin g, hp.fast]

theorem BasicScale.rms_margin (hc : BasicScale C) (g : Prop) (hp : High C p) :
    √(C.R) * (p * √p * √|C.R ^ 3| * |hiss C|) ≲[faint] rebate g * (√p * C.P) := by
  unfold hiss height
  ugrow [hc.margin g, hp.fast]

theorem BasicScale.volume_margin (hc : BasicScale C) (g : Prop) (hp : High C p) :
    √|C.R ^ 4| * |hiss C| ≲[faint] rebate g * √(C.P / p) := by
  unfold hiss height
  ugrow [hc.margin g, hp.fast]

theorem BasicScale.product_margin (hc : BasicScale C) (g : Prop) (hp : High C p)
    (hk : High C k) (c : Bool) :
    √|C.R ^ 4| * |dust * (height C * height C)| ≲[faint]
      rebate g * (√p * k * √(if c then C.P else k)) := by
  unfold height
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    ugrow [hc.margin g, hp.fast, hk.fast]

/-! ## Transporting peak estimates -/

section
omit [Request] [Design] [Scene]

theorem times_eq (C : Cell) :
    C.times = Set.Icc (C.c.1 - 0.0002 * C.R) (C.c.1 + 0.0002 * C.R) := by
  ext t
  change |t - C.c.1| ≤ _ ↔ _ ≤ t ∧ t ≤ _
  rw [abs_le]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem lp_indicator {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure X} {S : Set X} {f : X → E} (hs : MeasurableSet S)
    (_hf : MemLp f 2 (μ.restrict S)) :
    lpNorm (S.indicator f) 2 μ = lpNorm f 2 (μ.restrict S) := by
  rw [← toReal_eLpNorm,
    eLpNorm_indicator_eq_eLpNorm_restrict hs, toReal_eLpNorm]

theorem lp_comp_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Type*} [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {a : ENNReal}
    {f : Y → E} {t : X → Y} (ht : MeasurePreserving t μ (a • ν))
    (ha : a ≠ ⊤) (h0 : a ≠ 0) (hf : MemLp f 2 ν) :
    MemLp (f ∘ t) 2 μ ∧ lpNorm (f ∘ t) 2 μ = √(a.toReal) * lpNorm f 2 ν := by
  have hs := hf.smul_measure ha
  have h := hs.comp_measurePreserving ht
  refine ⟨h, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_comp_measurePreserving hs.aestronglyMeasurable ht,
    eLpNorm_smul_measure_of_ne_zero h0]
  simp [ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

theorem plus_peak [Period] {C : Cell} (hc : 0 ≤ C.R) {f : ℝ → ℝ}
    (hf : MemLp f 2 twoTimes) (A : ℝ) :
    ∃ b : ℝ → ℝ, MemLp b 2 ∧
      lpNorm b 2 volume ≤ |A| * √(C.R) + √8 * lpNorm f 2 twoTimes ∧
      ∀ t ∈ C.times, |C.tick t| ≤ 1 → b t = |A| + |f (C.tick t)| := by
  have hS : MeasurableSet C.times := times_eq C ▸ measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict C.times) := by rw [times_eq]; infer_instance
  have ht : MemLp (fun _ => |A|) 2 (volume.restrict C.times) := memLp_const _
  have hu := (memLp_indicator_iff_restrict hS).mpr ht
  unfold twoTimes at *
  have hv := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hf
  obtain ⟨hw, ew⟩ := lp_comp_smul C.tick_measure (by simp) (by simp) hv
  refine ⟨_, hu.add hw.norm, ?_, ?_⟩
  · apply (lpNorm_add_le hu (by norm_num)).trans
    rw [lp_indicator hS ht, lpNorm_const' (by simp) (by simp),
      lpNorm_norm hw.aestronglyMeasurable, ew, lp_indicator measurableSet_Icc hf]
    simp [Real.sqrt_eq_rpow, times_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (max_le (by linarith) hc) (by positivity)) (abs_nonneg _)
  · intro t h h'
    simp [h, show C.tick t ∈ Set.Icc (-1) 1 from abs_le.mp h']

end

/-- Time envelope on the tube. -/
def TubePeak (C : Hy Cell) (q : Hy (ℝ → S3)) (F : Hy (ℝ → S3 → ℝ))
    (g : Prop) (B : Hy ℝ) : Prop :=
  ∃ b : Hy (ℝ → ℝ), Ev (MemLp b 2) ∧ Cost g (lpNorm b 2 volume) B ∧
    Ev (∀ t ∈ C.times, ∀ y ∈ C.viewport q t, F t y ≤ b t)

variable {q : Hy (ℝ → S3)} {t : Hy ℝ}

theorem TubePeak.transfer {F : Hy (ℝ → S3 → ℝ)} {b : Hy (ℝ → ℝ)} {A B : Hy ℝ}
    (hc : Arena C) (hb : Ev (MemLp b 2 twoTimes))
    (hn : lpNorm b 2 twoTimes ≲[faint] rebate g * B)
    (ha : √(C.R) * A ≲[faint] rebate g * B)
    (hf : ∀ (t : Hy ℝ) (_ : Ev (t ∈ C.times)) (y : Hy S3), Ev (y ∈ C.viewport q t) →
      F t y ≲[faint] |A| + |b (C.tick t)|) :
    TubePeak C q F g B := by
  obtain ⟨v, hv⟩ := ev_exists.mp <| (hc.scale.radius.and hb).mono fun h =>
    plus_peak h.1.1.le h.2 A
  obtain ⟨D, hD, -, h⟩ := faint.uniform
    (fun z : ℝ × S3 => z.1 ∈ C.times ∧ z.2 ∈ C.viewport q z.1)
    (fun z => F z.1 z.2) (fun z => v z.1)
    (by
      intro z hz
      obtain ⟨ht, hy⟩ := ev_and.mp hz
      have he : Ev (v z.1 = |A| + |b (C.tick z.1)|) := by
        filter_upwards [ht, (of_times ht).tick hc, hv] with _ ht ht' hv
        exact hv.2.2 _ ht (ht'.trans (by norm_num))
      ugrow [hf z.1 ht z.2 hy, he])
  refine ⟨_, hv.mono (fun x => x.1.norm.const_smul D), cost_iff.mpr ?_, ?_⟩
  · have he : Ev (lpNorm (D • (fun t => ‖v t‖)) 2 volume =
        |D| * lpNorm v 2 volume) := hv.mono fun x => by
      rw [lpNorm_const_smul, lpNorm_norm x.1.aestronglyMeasurable]
      simp
    have h0 : Ev (0 ≤ lpNorm v 2 volume) := .of_forall lpNorm_nonneg
    ugrow [he, hD, hv.mono (fun x => x.2.1), h0, hn, ha]
  · filter_upwards [h] with _ h t ht y hy
    exact (le_abs_self _).trans (h (t, y) ⟨ht, hy⟩)

/-! ## Viewport geometry -/

omit [Scene] in
theorem measurable_viewport [Moment] (C : Cell) (q : ℝ → S3) (t : ℝ) :
    MeasurableSet (C.viewport q t) :=
  (measurableSet_le (measurable_id.dist measurable_const) measurable_const).inter
    (measurableSet_le (measurable_id.dist measurable_const) measurable_const)

omit [Request] [Design] [Scene] in
theorem measurable_zone [LocalGeoAPI] [Period] (C : Cell) : MeasurableSet C.zone :=
  measurableSet_le (continuous_cdist.comp' (continuous_id.prodMk continuous_const)).measurable
    measurable_const

/-- Enlarged viewport (at the same time). -/
structure Onstage (C : Hy Cell) (q : Hy (ℝ → S3)) (t : Hy ℝ) (y : Hy S3) : Prop where
  here : Here .space C view y
  path : Ev (OnPath C q (t, y))

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem cross_rel :
    Ev (0 < N ^ (-cross₂)) ∧
    (N ^ (-cross₂) ≲ 1) ∧
    (pitch ≲ N ^ (-cross₂)) := by
  price []

variable {y : Hy S3}

theorem near_viewport (hc : Arena C) (ht : Ev (t ∈ C.times))
    (hy : Ev (y ∈ C.viewport q t)) {x : Hy S3} (hx : dist x y ≺ C.R * N ^ (-cross₂)) :
    Onstage C q t x := by
  have hr := hc.scale.radius.mono (fun h => h.1)
  have hxy : Ev (dist x y ≤ 0.00005 * C.R ∧
      dist x y ≤ (1/4) * C.R * N ^ (-cross₂)) := by
    ugrow [hx, hr, cross_rel]
  have h : Ev (dist x C.c.2 ≤ 0.00025 * C.R) := by
    filter_upwards [hxy, hy] with _ h hy
    exact (dist_triangle x y _).trans (by linarith [h.1, hy.1])
  refine ⟨⟨0.00025, WithTop.coe_lt_coe.mpr (by norm_num), h⟩, ?_⟩
  filter_upwards [hxy, h, ht, hy, hr] with _ hxy h ht hy hr
  refine ⟨max_le ?_ ?_, (dist_triangle x y _).trans ?_⟩
  · change |t - C.c.1| ≤ _
    exact le_trans ht (by linarith)
  · exact h.trans (by linarith)
  · change _ + dist y (q t) ≤ _
    linarith [hxy.2, hy.2]

theorem viewport_onstage (hc : Arena C) (ht : Ev (t ∈ C.times))
    (hy : Ev (y ∈ C.viewport q t)) :
    Onstage C q t y :=
  near_viewport hc ht hy (by simp only [dist_self]; ugrow [hc.scale.radius, cross_rel])

theorem ball_onstage (hc : Arena C) (ht : Ev (t ∈ C.times))
    (hy : Ev (y ∈ C.viewport q t)) (hk : High C k)
    {x : Hy S3} (hx : Ev (x ∈ closedBall y k⁻¹)) :
    Onstage C q t x := by
  change Ev (dist x y ≤ k⁻¹) at hx
  have h0 : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
  exact near_viewport hc ht hy (by ugrow [h0, hx, hk.pitch_sep, pitch_scale, cross_rel])

/-- A slightly larger ball: use RMS at a comparable, slightly smaller
frequency. -/
abbrev slack [Moment] (k : ℝ) := k / stretch

theorem High.slack_scale (hk : High C k) (hc : BasicScale C) :
    Ev (1 ≤ slack k ∧ slack k ≤ k) ∧
    (slack k ≐[faint] k) ∧
    (k⁻¹ ≺ 10 / slack k) := by
  unfold slack
  ugrow [stretch_scale, hk.fast, hc.radius]

theorem High.widen (hk : High C k) (hc : BasicScale C) : High C (slack k) where
  one_le := (hk.slack_scale hc).1.mono fun h => h.1
  low := by ugrow [hk.low, hk.slack_scale hc]
  high := by ugrow [hk.high, hk.slack_scale hc]

theorem Match.widen [LocalGeoAPI] (hc : Arena C) (hy : Here .space C view y)
    (hk : High C k) {x : Hy S3} {X : Hy (V 3)} (h : Match .space C view x X)
    (hx : Ev (x ∈ closedBall y k⁻¹)) :
    Ev (intoCube X ∈ closedBall (C.focus .space y) (10 / slack k)) := by
  have hd := (h.paired hc).rate (hy.paired hc)
  change dist x y ≐ ‖intoCube X - C.focus .space y‖ at hd
  change Ev (dist x y ≤ k⁻¹) at hx
  have h0 : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
  simp only [mem_closedBall, dist_eq_norm]
  ugrow [h0, hx, hd, hk.slack_scale hc.scale]

omit [Request] [Design] [Scene] in
theorem lp_box [LocalGeoAPI] {n : ℕ} {E : Type*} [NormedAddCommGroup E] {f : V n → E}
    (hf : Continuous f) (hp : TPer f)
    {K : Set (V n)} (hk : IsCompact K) :
    lpNorm ((intoCube ⁻¹' K).indicator f) 2 tvol ≤ lpNorm f 2 (volume.restrict K) := by
  have hm := hk.measurableSet
  have hK := hm.preimage cube_measurable
  rw [lp_indicator hK ((memLp_tvol hf 2).restrict _),
    lp_two hf.aestronglyMeasurable, lp_two hf.aestronglyMeasurable]
  apply Real.sqrt_le_sqrt
  rw [← integral_indicator hK, ← integral_indicator hm]
  have e : (intoCube ⁻¹' K).indicator (fun X => ‖f X‖ ^ 2) =
      fun X => K.indicator (fun Y => ‖f Y‖ ^ 2) (intoCube X) := by
    ext X
    simp [Set.indicator, cube_per hp]
    rfl
  rw [e, integral_cube]
  refine setIntegral_le_integral ((integrable_indicator_iff hm).mpr ?_)
    (Filter.Eventually.of_forall (fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact hk

/-! ## Token estimates by comparison -/

omit [Request] [Design] [Scene] in
theorem continuous_slice {E : Type*} [TopologicalSpace E]
    {f : V 4 → E} (hf : Continuous f) (t : ℝ) :
    Continuous fun x => f (vecT t x) :=
  hf.comp' (vecT_continuous.comp' (continuous_const.prodMk continuous_id))

section
variable [RawKit] {U : CylZone}

/-- A displayed model for a field, with comparison on the patch
and gain when requested. The Boolean indicates a correction. -/
structure Seen (C : Hy Cell) (H : Hy Head) (p : Hy ℝ) (U : CylZone)
    (v : Hy RawField) (f : Hy PaneView) (c : Bool) (g : Prop) : Prop
    extends Showpiece C U (height C) p v f, LitLevel C H p f c g where
  arena : Arena C
  check : U.check
  here : c = true → ∀ y : Hy ESU, U.left y → Here .cyl C booth y

variable {v : Hy RawField} {f : Hy PaneView} {c : Bool}

namespace Seen

variable (h : Seen C H p U v f c g) {x : Hy ESU} {X : Hy (V 4)}
include h

theorem level : Level C H p f c 1 := h.lit.level

theorem mag_cont : Ev (Continuous (fieldMag p v)) :=
  h.toScreenLink.continuous h.high

theorem quiet (hc : c = true) (hx : ¬ Here .cyl C booth x) :
    ‖fieldMag p v x‖ ≺[coarse] 1 :=
  ((h.magnitude h.high).left x).quiet (fun hn => hx (h.here hc x hn))

theorem outside (hc : c = true) (hx : Ev (x ∉ C.zone)) :
    fieldMag p v x ≺[coarse] 1 := by
  have hn : ¬ Here .cyl C booth x := fun hn => ev_not.mp hx (hn.zone h.arena)
  ugrow [h.quiet hc hn]

theorem tail (hc : c = true) (hx : ¬ Here .cyl C view x) :
    ‖fieldMag p v x‖ ≺[coarse] 1 :=
  h.quiet hc (fun hn => hx (hn.mono booth_le_view))

theorem echo (hm : Match .cyl C view x X) :
    Echo (height C) (fieldMag p v x) (mag (f X)) :=
  (h.magnitude h.high).echo h.check hm

theorem bound (hm : Match .cyl C view x X) :
    ‖fieldMag p v x‖ ≲[faint] |hiss C| + ‖f X‖ := by
  unfold hiss
  ugrow [(h.echo hm).error, mag_bound (f X)]

variable [LocalGeoAPI]

theorem point (hx : Ev (x ∈ C.zone)) :
    Cost g (fieldMag p v x) (p ^ 2) := by
  apply cost_iff.mpr
  ugrow [h.bound ((of_zone hx).focus h.arena), h.lit.point h.high (C.focus .cyl x),
    h.arena.scale.point g h.high]

variable [BaseAPI]

theorem volume_bound (hc : c = true) :
    Cost g (lpNorm (fieldMag p v) 2 cylVol) √(C.P / p) := by
  apply cost_iff.mpr
  have he := (h.arena.pocket .cyl view).lp (B := 1) h.arena.scale.hiss_lower
    (h.mag_cont.mono (fun z => memLp_cylVol z))
    (h.level.continuous.mono fun z => memLp_tvol z _)
    (fun _ => h.tail hc)
    (fun _ _ hm => by simpa using h.bound hm)
  change lpNorm (fieldMag p v) 2 cylVol ≲[faint]
    √|C.R ^ 4| * |hiss C| + |1| * lpNorm f 2 tvol at he
  ugrow [he, h.volume hc, h.arena.scale.volume_margin g h.high]

omit [LocalGeoAPI] in
theorem space_lp (t : Hy ℝ) :
    Ev (MemLp (fun y : S3 => fieldMag p v (t, y)) 2 area3) :=
  h.mag_cont.mono (fun z =>
    memLp_area3 (z.comp' (continuous_const.prodMk continuous_id)))

omit [LocalGeoAPI] [BaseAPI] in
theorem slice_point (hc : c = true) (t : Hy ℝ)
    {Y : Hy (V 3)} (hy : Match .space C view y Y) :
    ‖fieldMag p v (t, y)‖ ≲[faint] |hiss C| + ‖f (vecT (C.tick (C.unwind t)) Y)‖ := by
  by_cases hx : Here .cyl C view (t, y)
  · have he : Ev (fieldMag p v (C.unwind t, y) = fieldMag p v (t, y)) :=
      .of_forall (C.per_unwind (per_mag p v) t y)
    ugrow [he, h.bound (hy.join h.arena hx.now)]
  · ugrow [h.tail hc hx, h.arena.scale.hiss_lower, faint_coarse]

theorem slice (hc : c = true) (t : Hy ℝ) :
    lpNorm (fun y : S3 => fieldMag p v (t, y)) 2 area3 ≲[faint] √p := by
  let T : Hy ℝ := C.tick (C.unwind t)
  have he : lpNorm (fun y : S3 => fieldMag p v (t, y)) 2 area3 ≲[faint]
      √|C.R ^ 3| * |hiss C| + |1| * lpNorm (fun X => f (vecT T X)) 2 tvol :=
    (h.arena.pocket .space view).lp (B := 1) h.arena.scale.hiss_lower (h.space_lp t)
      (h.level.continuous.mono (fun z => memLp_tvol (continuous_slice z T) _))
      (fun _ hn => h.tail hc fun hx => hn hx.space)
      (fun _ _ hm => by simpa using h.slice_point hc t hm)
  ugrow [he, h.arena.scale.slice_margin g h.high, rebate_scale g, h.level.slice T]

section
variable {U' : CylZone} {v' : Hy RawField} {f' : Hy PaneView} {c' : Bool} {g' : Prop}
  (h' : Seen C H k U' v' f' c' g')
include h'

omit [LocalGeoAPI] [BaseAPI] in
theorem product_point (hm : Match .cyl C view x X) :
    ‖(fieldMag p v * fieldMag k v') x‖ ≲[faint]
      |dust * (height C * height C)| + |1| * ‖‖f X‖ * ‖f' X‖‖ := by
  have he : Echo (height C * height C) (fieldMag p v x * fieldMag k v' x)
      (mag (f X) * mag (f' X)) :=
    (h.echo hm).smul (h'.echo hm)
  simp only [Pi.mul_apply]
  ugrow [he.error, mag_bound (f X), mag_bound (f' X)]

theorem product [IncidenceAPI] :
    Cost (g ∨ g') (lpNorm (fieldMag p v * fieldMag k v') 2 (cylVol.restrict C.zone))
      (√p * k * √(if c' then C.P else k)) := by
  apply cost_iff.mpr
  have ha : 1 ≲[coarse] dust * (height C * height C) := by ugrow [h.lower, dust_scale]
  have he : lpNorm (fieldMag p v * fieldMag k v') 2 (cylVol.restrict C.zone) ≲[faint]
      √|C.R ^ 4| * |dust * (height C * height C)| +
        |1| * lpNorm (fun X => ‖f X‖ * ‖f' X‖) 2 tvol :=
    (h.arena.pocket .cyl view).lpOn (B := 1) ha (.of_forall (measurable_zone C))
      ((h.mag_cont.and h'.mag_cont).mono fun z => (memLp_cylVol (z.1.mul z.2)).restrict _)
      ((h.level.continuous.and h'.level.continuous).mono fun z =>
        memLp_tvol (z.1.norm.mul z.2.norm) 2)
      (fun _ hx hn => (hn (of_zone hx)).elim)
      (fun _ _ _ hm => h.product_point h' hm)
  ugrow [he, h.lit.product h'.lit h.arena.scale h.high h'.high,
    h.arena.scale.product_margin (g ∨ g') h.high h'.high c']

end
end Seen

/-!
## Tube estimates
-/

/-- Display with a discounted estimate, dominating along a tube. -/
structure Zoom (C : Hy Cell) (H : Hy Head) (p : Hy ℝ) (v : Hy RawField)
    (f : Hy PaneView) (c : Bool) (g : Prop) (q : Hy (ℝ → S3)) : Prop where
  arena : Arena C
  high : High C p
  space_lp (t : Hy ℝ) : Ev (MemLp (fun y : S3 => fieldMag p v (t, y)) 2 area3)
  level : Level C H p f c (rebate g)
  bound {t : Hy ℝ} (ht : Ev (t ∈ C.times))
    {y : Hy S3} (hy : Onstage C q t y)
    {Y : Hy (V 3)} (hm : Match .space C view y Y) :
    ‖fieldMag p v (t, y)‖ ≲[faint] |hiss C| + ‖f (vecT (C.tick t) Y)‖

variable [LocalGeoAPI] [BaseAPI]

theorem Seen.zoom (h : Seen C H p U v f c g) (hq : Admits C q) :
    ∃ f' : Hy PaneView, Zoom C H p v f' c g q := by
  obtain ⟨f', hl, hb⟩ := h.lit.track hq
  refine ⟨_, h.arena, h.high, h.space_lp, hl, ?_⟩
  intro t ht y hy Y hm
  have hz := hm.join h.arena (of_times ht)
  have hx := h.bound hz
  have he : Ev (f (C.chart.focus (t, y)) - f' (C.chart.focus (t, y)) =
      f (vecT (C.tick t) Y) - f' (vecT (C.tick t) Y)) := by
    filter_upwards [hz.eq, h.level.per, hl.per] with _ he hp hp'
    change _ = C.chart.focus (t, y) at he
    rw [← he, cube_per hp, cube_per hp']
  vgrow! [hx, hb (t, y) hy.path, he, h.arena.scale.hiss_lower, faint_coarse]

namespace Zoom

variable (h : Zoom C H p v f c g q)
include h

/-- Slice L² comparison on a subset of the enlarged viewport;
on the model side, free to modify away from the subset (e.g. to
restrict also to a subset). -/
theorem lp (ht : Ev (t ∈ C.times)) {s : Hy (Set S3)} (hs : Ev (MeasurableSet s))
    (ho : ∀ y : Hy S3, Ev (y ∈ s) → Onstage C q t y)
    {F : Hy (V 3 → Display)} (hF : Ev (MemLp F 2 tvol))
    (he : ∀ (y : Hy S3) (Y : Hy (V 3)), Ev (y ∈ s) → Match .space C view y Y →
      Ev (f (vecT (C.tick t) Y) = F Y)) :
    lpNorm (fun y : S3 => fieldMag p v (t, y)) 2 (area3.restrict s) ≲[faint]
      √|C.R ^ 3| * |hiss C| + |1| * lpNorm F 2 tvol := by
  refine (h.arena.pocket .space view).lpOn (B := 1) h.arena.scale.hiss_lower hs
    ((h.space_lp t).mono (fun z => z.restrict s)) hF
    (fun y hy hn => (hn (ho y hy).here).elim) ?_
  intro y Y hy hm
  vgrow [h.bound ht (ho y hy) hm, he y Y hy hm]

theorem tube_slice (ht : Ev (t ∈ C.times)) :
    Cost g (lpNorm (fun y : S3 => fieldMag p v (t, y)) 2
      (area3.restrict (C.viewport q t))) √p := by
  apply cost_iff.mpr
  have he := h.lp ht (.of_forall (measurable_viewport C q t))
    (fun _ => viewport_onstage h.arena ht)
    (h.level.continuous.mono fun z => memLp_tvol (continuous_slice z (C.tick t)) _)
    (fun _ _ _ _ => .of_forall rfl)
  ugrow [he, h.level.slice (C.tick t), h.arena.scale.slice_margin g h.high]

omit [BaseAPI] in
theorem tube_peak :
    TubePeak C q (fun t y => fieldMag p v (t, y)) g (p * √(C.P)) := by
  obtain ⟨b, hb, hn⟩ := h.level.endpoint
  refine TubePeak.transfer h.arena (hb.mono (fun z => z.1)) ?_
    (h.arena.scale.peak_margin g h.high) ?_
  · have hk : √(if c then C.P else p) ≲[faint] √(C.P) := by
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        ugrow [h.arena.scale.pos, h.high.high]
    ugrow [hn, hk]
  · intro t ht y hy
    have ho := viewport_onstage h.arena ht hy
    ugrow [h.bound ht ho (ho.here.focus h.arena),
      hb.mono (fun z => z.2 (C.tick t) (C.focus .space y))]

/-- RMS inside one ball. Compare the slice L² to that on the slightly
larger ball in the torus model. -/
theorem rms_point (ht : Ev (t ∈ C.times)) (hy : Ev (y ∈ C.viewport q t)) (hk : High C k) :
    ballRms k (fieldMag p v) t y ≲[faint]
      |k * √k * √|C.R ^ 3| * (|hiss C|)| +
        |boxRms (slack k) f (C.tick t) (C.focus .space y)| := by
  let K : Hy (Set (V 3)) := closedBall (C.focus .space y) (10 / slack k)
  let F : Hy (V 3 → Display) := (intoCube ⁻¹' K).indicator (fun Y => f (vecT (C.tick t) Y))
  have hF : Ev (MemLp F 2 tvol) := by
    filter_upwards [h.level.continuous] with _ hc
    exact (memLp_tvol (continuous_slice hc (C.tick t)) _).indicator
      (measurableSet_closedBall.preimage cube_measurable)
  have he : Ev (0 ≤ lpNorm F 2 tvol ∧
      lpNorm F 2 tvol ≤ lpNorm (fun Y => f (vecT (C.tick t) Y)) 2
        (volume.restrict (closedBall (C.focus .space y) (10 / slack k)))) :=
    (h.level.continuous.and h.level.per).mono fun z =>
      ⟨lpNorm_nonneg, lp_box (continuous_slice z.1 _) (TPer_slice z.2 _) (isCompact_closedBall ..)⟩
  have hl := h.lp ht (.of_forall measurableSet_closedBall)
    (fun _ => ball_onstage h.arena ht hy hk) hF (by
      intro x X hx hm
      have hw := hm.widen h.arena (viewport_onstage h.arena ht hy).here hk hx
      exact hw.mono (fun z => (Set.indicator_of_mem (Set.mem_preimage.mpr z)
        (fun Y => f (vecT (C.tick t) Y))).symm))
  unfold ballRms boxRms
  ugrow [he, hl, hk.slack_scale h.arena.scale]

theorem tube_rms (hk : High C k) (hle : Ev (k ≤ p)) :
    TubePeak C q (ballRms k (fieldMag p v)) g (√k * C.P) := by
  have hs := hk.slack_scale h.arena.scale
  obtain ⟨b, hb, hn⟩ := h.level.rms (hk.widen h.arena.scale)
    ((hs.1.and hle).mono fun z => z.1.2.trans z.2)
  refine TubePeak.transfer h.arena (hb.mono (fun z => z.1)) ?_
    (h.arena.scale.rms_margin g hk) ?_
  · ugrow [hn, hs]
  · intro t ht y hy
    have he : Ev (0 ≤ boxRms (slack k) f (C.tick t) (C.focus .space y)) := by
      filter_upwards [hs.1] with _ hs
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hs.1) (Real.sqrt_nonneg _)) lpNorm_nonneg
    ugrow [h.rms_point ht hy hk, he, hb.mono (fun z => z.2 (C.tick t) (C.focus .space y))]

end Zoom

theorem Seen.estimate (h : Seen C H p U v f c g) :
    TokenEstimate C p v c g where
  point := h.point
  outside hc _ hy := h.outside hc hy
  slice := h.slice
  volume := h.volume_bound
  tube_slice hq _ ht := by
    obtain ⟨_, hz⟩ := h.zoom hq
    exact hz.tube_slice ht
  tube_peak hq := by
    obtain ⟨_, hz⟩ := h.zoom hq
    exact hz.tube_peak
  tube_rms hq _ hk hle := by
    obtain ⟨_, hz⟩ := h.zoom hq
    exact hz.tube_rms hk hle

end

/-! ## Supply hypothesis and discharge -/

theorem Showpiece.audible [RawKit] {U : CylZone} {A : Hy ℝ}
    {v : Hy RawField} {f : Hy PaneView}
    (h : Showpiece C U A p v f) (X : Hy (V 4)) :
    Audible (U.right X) (f X) := by
  apply Audible.pi
  rintro (i | i)
  · exact (h.body.link.right X).eval i
  · exact (h.connection.link.right X).eval i

theorem Hearing.transfer [LocalGeoAPI] {U : CylZone} {B : Hy ℝ} {x z : Hy ℂ}
    (h : Hearing C U (B * (C.R * C.P) ^ 100) x z) (hc : Arena C) (hu : U.check)
    (hz : ‖z‖ ≲[faint] rebate g * B) :
    Cost g ‖x‖ B := by
  apply cost_iff.mpr
  vgrow! [(h.echo hu).error, hc.jac_rate .cyl, hz, hc.scale.margin g]

def Variant.zone {l : Hy Clip} (v : Variant C p l) : CylZone where
  check := v.normal
  left := fun _ => True
  right := v.present

variable [Stage] [KitSym] [Kit]

/-- A supply of model profiles for tested inputs. We need comparison
on the original profile, as well as the shard decomposition, spread
in case of a lively input. -/
structure Supply [Pace] [Span] [Front.RakeData] (i : HPane) (C : Hy Cell) : Prop where
  tune : InTune C
  input {p : Hy ℝ} {x : Hy RunField} (hp : Band C p) (hx : Tested i x) :
    ∃ l : Hy Clip, Mic C p .all x l ∧ Issued C p l (Lively i x)

variable [SlotAPI] [LocalGeoAPI] [BaseAPI] [KernelAPI] [SnapAPI] [SnapFleetTorus]

theorem Mic.variant (hc : InTune C) {x : Hy RunField} {l : Hy Clip}
    (hx : Mic C p .all x l) (v : Variant C p l) :
    Mic C p v.zone x v.clip := by
  cases v with
  | main => exact hx
  | localized h => exact ⟨Candle.pin hc hx.high hx.modest h, hx.band⟩

namespace Supply

variable [RawKit] [StageOK] [StageDuo] [TieSym] [BandsAPI] [CutAPI]
variable [Pace] [Mosaic] [MosaicOK] [Span] [Front.RakeData] [BeamAPI] [TieKernelAPI]
variable [IncidenceAPI] [SpectralAPI]
variable {i : HPane} (h : Supply i C)

include h

variable [Primitive] [KitPencil] [ExtractionBandsAPI]

theorem token {v : Hy RawField} {c : Bool} (hv : Token i C @p @v c g) :
    ∃ (U : CylZone) (f : Hy PaneView), Seen C C.head p U v f c g := by
  have hc := h.tune
  have hs := SpectralAPI.spectral hc.scale hc.round
  cases hv with
  | single hp hx hg =>
    obtain ⟨_, h1, hi⟩ := h.input hp hx
    have hl := hs.lit_single hp.toHigh hi (fun a X =>
      ((h1.variant hc a).single hc.scale).audible X)
    exact ⟨_, _, h1.single hc.scale, hl.weaken hg, hc.toArena, trivial, by simp⟩
  | pair he hk hp hq hx hy hg =>
    obtain ⟨_, hm⟩ := he.model hc.toArena
    obtain ⟨_, h1, hi⟩ := h.input hp hx
    obtain ⟨_, h2, hj⟩ := h.input hq hy
    have hl := hs.lit_tied hc.scale (hm.source hk.toHigh) hp.toHigh hq.toHigh hi hj
      (fun a b X =>
        ((Mic.pair hc hm hk (h1.variant hc a) (h2.variant hc b)).audible X).mono (fun z => z.2))
    exact ⟨_, _, Mic.pair hc hm hk h1 h2, hl.weaken hg, hc.toArena,
      ⟨trivial, trivial, trivial⟩, fun _ _ z => z.1⟩

variable [RawBasic] [Pencil.API] [ThroughAPI]

/-- All the core estimates follow from the supply hypothesis. -/
theorem estimates : Estimates i C := by
  have hc := h.tune
  have hs := SpectralAPI.spectral hc.scale hc.round
  constructor
  · intro p v t g hv
    obtain ⟨_, _, h1⟩ := h.token hv
    exact h1.estimate
  · intro p q v w t u g g' hv hw
    obtain ⟨_, _, h1⟩ := h.token hv
    obtain ⟨_, _, h2⟩ := h.token hw
    exact h1.product h2
  -- mismatch: cubic, zero on model side
  · intro e he trim p q r x y z t u v g g' l hx hy hz hp hq
    obtain ⟨_, _, h1⟩ := h.token hx
    obtain ⟨_, _, h2⟩ := h.token hy
    obtain ⟨_, _, h3⟩ := h.token hz
    obtain ⟨_, hm⟩ := he.model hc.toArena
    have h0 := hs.mismatch hm.window h1.high h2.high h3.high hp hq
      (h1.level.color.and (h2.level.color.and h3.level.color))
    have hh := cube_compare hc.toStudio hm trim h1.toShowpiece h2.toShowpiece h3.toShowpiece
    apply (Hearing.transfer (B := C.P) (g := True)
      (hh.mono (by unfold height; ugrow [hc.scale.fast]))
      hc.toArena ⟨h1.check, h2.check, h3.check⟩ (by vgrow [h0])).improved
    trivial
  -- The three interaction bounds: for the right side of each
  -- comparison, use the discount estimate, with localization via
  -- the same comparison for variants.
  · intro e p q x y z he hk hp hq hw hx hy hz trim
    obtain ⟨_, hm⟩ := he.model hc.toArena
    obtain ⟨_, h1, hi⟩ := h.input hk hx
    obtain ⟨_, h2, hj⟩ := h.input hp hy
    obtain ⟨_, h3, hl⟩ := h.input hq hz
    apply (compareA hc hm trim h1 h2 h3).transfer hc.toArena ⟨trivial, trivial, trivial⟩
    apply hs.discountA hc.scale (hm.source hk.toHigh) hp.toHigh hq.toHigh ⟨hw⟩ hi hj hl
    intro a b c
    exact (compareA hc hm trim
      (h1.variant hc a) (h2.variant hc b) (h3.variant hc c)).audible hc.toArena
  · intro e f p q r s x y z t he hf hk hp hq hr hs' hw hx hy hz ht trim
    obtain ⟨_, hm⟩ := he.model hc.toArena
    obtain ⟨_, hn⟩ := hf.model hc.toArena
    obtain ⟨_, h1, hi⟩ := h.input hp hx
    obtain ⟨_, h2, hj⟩ := h.input hq hy
    obtain ⟨_, h3, hl⟩ := h.input hr hz
    obtain ⟨_, h4, hu⟩ := h.input hs' ht
    apply (compareB hc hm hn trim hk h1 h2 h3 h4).transfer hc.toArena
      ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    apply hs.discountB hc.scale hm.window (hn.source hk.toHigh)
      hp.toHigh hq.toHigh hr.toHigh hs'.toHigh hw hi hj hl hu
    intro a b c d
    apply ((compareB hc hm hn trim hk
      (h1.variant hc a) (h2.variant hc b) (h3.variant hc c) (h4.variant hc d)).audible hc.toArena).mono
    rintro ⟨X, ⟨ha, hb⟩, hcd⟩
    exact ⟨X, ha, hb, hcd⟩
  · intro e f p q r s x y z t he hf hk hk' hp hq hr hs' hw hx hy hz ht
    obtain ⟨_, hm⟩ := he.model hc.toArena
    obtain ⟨_, hn⟩ := hf.model hc.toArena
    obtain ⟨_, h1, hi⟩ := h.input hp hx
    obtain ⟨_, h2, hj⟩ := h.input hq hy
    obtain ⟨_, h3, hl⟩ := h.input hr hz
    obtain ⟨_, h4, hu⟩ := h.input hs' ht
    apply (compareC hc hm hn hk hk' hw h1 h2 h3 h4).transfer hc.toArena
      ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    apply hs.discountC hc.scale (hm.source hk.toHigh) (hn.source hk'.toHigh)
      hp.toHigh hq.toHigh hr.toHigh hs'.toHigh hw hi hj hl hu
    intro a b c d
    apply ((compareC hc hm hn hk hk' hw
      (h1.variant hc a) (h2.variant hc b) (h3.variant hc c) (h4.variant hc d)).audible hc.toArena).mono
    rintro ⟨X, ⟨ha, hb⟩, hcd⟩
    exact ⟨X, ha, hb, hcd⟩

end Supply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

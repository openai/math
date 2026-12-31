module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral

/-!
# Area and polar coordinates

`area` (round area measure on the sphere) is defined by taking cones.
We prove positivity, orthogonal invariance, and measure preservation
for polar coordinates (`measurePreserving_polar`, `integral_polar`).
This last verifies the normalization directly by dilation and a
π-system. This follows the strategy and API usage (e.g. for radial
measure and generators) of Yury Kudryashov's argument in
`Mathlib.MeasureTheory.Constructions.HaarToSphere`, adapted here
for ambient measures and a length different from the default norm.

Also includes product measure facts with an extra leading coordinate,
both for ordinary volume and for area (`areaT`); see `volume_cons`,
`integral_cons`, `integral_areaT`, and `integral_polarT`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open HasIntegral.Extensions

open Filter _root_.MeasureTheory Set
open scoped Topology ENNReal

variable {d : ℕ}

/-! ## The cone construction -/

lemma area_apply {s : Set (X d)} (hs : MeasurableSet s) :
    area d s = d * volume (ang ⁻¹' s ∩ {x | 0 < len x ∧ len x < 1}) := by
  rw [area, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_ang hs,
    Measure.restrict_apply (measurable_ang hs)]

instance (d : ℕ) : IsFiniteMeasure (area d) where
  measure_univ_lt_top := by
    rw [area_apply MeasurableSet.univ, preimage_univ, univ_inter]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (lt_of_le_of_lt (measure_mono (fun _ h => h.2.le)) (isCompact_len_le d 1).measure_lt_top)

lemma ae_area (d : ℕ) : ∀ᵐ x ∂(area d), x ∈ shell d := by
  rw [ae_iff]
  change area d (shell d)ᶜ = 0
  have h : ang ⁻¹' (shell d)ᶜ ∩ {x | 0 < len x ∧ len x < 1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x h => h.1 (ang_mem (len_pos.mp h.2.1))
  rw [area_apply (measurableSet_shell d).compl, h, measure_empty, mul_zero]

@[simp] lemma restrict_area (d : ℕ) : (area d).restrict (shell d) = area d :=
  Measure.restrict_eq_self_of_ae_mem (ae_area d)

lemma pos_dim_of_shell {x : X d} (hx : x ∈ shell d) : 0 < d := by
  cases d with
  | zero => exact (ne_zero_of_mem_shell hx (Subsingleton.elim _ _)).elim
  | succ _ => exact Nat.succ_pos _

lemma area_pos {x : X d} (hx : x ∈ shell d) {s : Set (X d)} (hs : s ∈ 𝓝 x) :
    0 < area d s := by
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.mp hs
  apply lt_of_lt_of_le _ (measure_mono ht)
  rw [area_apply hto.measurableSet]
  refine pos_iff_ne_zero.mpr
    (mul_ne_zero (Nat.cast_pos.mpr (pos_dim_of_shell hx)).ne' (ne_of_gt ?_))
  let y := (1/2 : ℝ) • x
  have hy : 0 < len y ∧ len y < 1 := by
    rw [len_smul, len_of_mem_shell hx]; norm_num
  have ha : ang y ∈ t := by rwa [ang_smul (by norm_num), ang_of_mem hx]
  exact volume.measure_pos_of_mem_nhds (x := y)
    (inter_mem ((continuousAt_ang (len_pos.mp hy.1)) (hto.mem_nhds ha))
      (continuous_len.continuousAt (isOpen_Ioo.mem_nhds hy)))

lemma area_pos_within {x : X d} (hx : x ∈ shell d) {s : Set (X d)} (hs : s ∈ 𝓝[shell d] x) :
    0 < area d s := by
  obtain ⟨t, hto, hxt, h⟩ := mem_nhdsWithin.mp hs
  apply lt_of_lt_of_le (area_pos hx (hto.mem_nhds hxt))
  exact measure_mono_ae ((ae_area d).mono (fun _ hx hy => h ⟨hy, hx⟩))

lemma area_univ_pos (hd : 0 < d) : 0 < area d univ := by
  obtain ⟨_, hx⟩ := nonempty_shell hd
  exact area_pos hx univ_mem

variable {E : Type*} [NormedAddCommGroup E]

lemma integrable_area {f : X d → E} (hf : ContinuousOn f (shell d)) :
    Integrable f (area d) := by
  rw [← restrict_area]
  exact hf.integrableOn_compact (isCompact_shell d)

lemma eqOn_of_ae_area {f g : X d → E} (hf : ContinuousOn f (shell d))
    (hg : ContinuousOn g (shell d)) (h : f =ᵐ[area d] g) : EqOn f g (shell d) := by
  intro x hx
  by_contra hne
  have hs : {x | f x ≠ g x} ∈ 𝓝[shell d] x :=
    (((hf.sub hg) x hx).tendsto.eventually_ne (sub_ne_zero.mpr hne)).mono
      fun _ h => sub_ne_zero.mp h
  exact (area_pos_within hx hs).ne' (ae_iff.mp h)

/-! ## Orthogonal invariance -/

section
variable (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x)
include hU

lemma bijective_of_len : Function.Bijective U := by
  have hi : Function.Injective U := by
    intro x y h
    rw [← sub_eq_zero, ← len_eq_zero, ← hU, map_sub, h, sub_self, len_zero]
  exact ⟨hi, LinearMap.surjective_of_injective (f := U.toLinearMap) hi⟩

lemma dot_map_of_len (x y : X d) : U x ⬝ᵥ U y = x ⬝ᵥ y := by
  have h := len_add_sq (U x) (U y)
  rw [← map_add, hU, hU, hU, len_add_sq] at h
  exact mul_left_cancel₀ two_ne_zero (add_left_cancel (add_right_cancel h.symm))

lemma abs_det_of_len : |U.det| = 1 := by
  let M := LinearMap.toMatrix' U.toLinearMap
  have h : M.transpose * M = 1 := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    change U (axis (X d) i) ⬝ᵥ U (axis (X d) j) = _
    rw [dot_map_of_len U hU, axis_dot, Matrix.one_apply]
    exact Pi.single_apply _ _ _
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  have e : U.det = M.det := (LinearMap.det_toMatrix' _).symm
  rw [sq_abs, e, sq, one_pow]
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det h

lemma volume_preserving_of_len : MeasurePreserving U := by
  refine ⟨U.continuous.measurable, ?_⟩
  have h : U.det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_of_len U hU]
    exact one_ne_zero
  refine (volume.map_linearMap_addHaar_eq_smul_addHaar h).trans ?_
  change ENNReal.ofReal |U.det⁻¹| • _ = _
  rw [abs_inv, abs_det_of_len U hU, inv_one, ENNReal.ofReal_one, one_smul]

lemma area_preserving : MeasurePreserving U (area d) (area d) := by
  refine ⟨U.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs, area_apply hs,
    area_apply (U.continuous.measurable hs)]
  have hm : MeasurableSet (ang ⁻¹' s ∩ {x | 0 < len x ∧ len x < 1}) :=
    (measurable_ang hs).inter (continuous_len.measurable measurableSet_Ioo)
  rw [← (volume_preserving_of_len U hU).measure_preimage hm.nullMeasurableSet]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ang, hU, map_smul]

lemma integral_area_comp [NormedSpace ℝ E] (f : X d → E) :
    ∫ x, f (U x) ∂(area d) = ∫ x, f x ∂(area d) :=
  (area_preserving U hU).integral_comp
    (U.continuous.measurableEmbedding (bijective_of_len U hU).injective) f

end

lemma integral_area_neg [NormedSpace ℝ E] (f : X d → E) :
    ∫ x, f (-x) ∂(area d) = ∫ x, f x ∂(area d) :=
  integral_area_comp (-ContinuousLinearMap.id ℝ (X d)) len_neg f

open scoped InnerProductSpace in
lemma exists_map_of_len {x y : X d} (h : len x = len y) :
    ∃ U : X d →L[ℝ] X d, (∀ v, len (U v) = len v) ∧ U x = y := by
  let e := toEuclid (ι := Fin d)
  let A := (ℝ ∙ (e x - e y))ᗮ.reflection
  let U := (e.trans (A.toContinuousLinearEquiv.trans e.symm)).toContinuousLinearMap
  have he (v) : toEuclid (U v) = A (e v) := e.apply_symm_apply _
  refine ⟨U, fun v => ?_, toEuclid.injective ?_⟩
  · rw [len_eq, he, A.norm_map]
    exact norm_toEuclid v
  · rw [he]
    exact Submodule.reflection_sub (by simpa only [e, norm_toEuclid] using h)

lemma area_singleton (hd : 2 ≤ d) (x : X d) : area d {x} = 0 := by
  have hdim : Module.finrank ℝ (ℝ ∙ x) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) {x}
  have hne : (ℝ ∙ x) ≠ ⊤ := by
    intro he
    rw [he, finrank_top, Module.finrank_fin_fun] at hdim
    exact Nat.not_succ_le_self _ (hd.trans hdim)
  rw [area_apply (measurableSet_singleton _)]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (volume.addHaar_submodule _ hne))
  rintro y ⟨(rfl : ang _ = _), _⟩
  exact Submodule.mem_span_singleton.mpr ⟨_, len_smul_ang y⟩

instance [Fact (2 ≤ d)] : NullSingletonClass (area d) := ⟨area_singleton Fact.out⟩

/-! ## Polar coordinates -/

/-- Measure with density `r^(d-1)` on positive radii. -/
def radVol (d : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal (r ^ (d-1))

lemma radVol_Iio (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    radVol d (Iio r) = ENNReal.ofReal (r ^ d / d) := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ d =>
    rw [radVol, withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, Nat.succ_sub_one,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1,
      ← intervalIntegral.integral_of_le hr, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.cast_succ]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => pow_nonneg hx.1.le _

lemma ae_radVol (d : ℕ) : ∀ᵐ r ∂(radVol d), 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private def radSpan (d : ℕ) : (radVol d).FiniteSpanningSetsIn (range Iio) where
  set n := Iio n
  set_mem n := mem_range_self _
  finite n := by
    cases d with
    | zero =>
      change radVol 1 (Iio _) < ∞
      rw [radVol_Iio Nat.one_pos (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_lt_top
    | succ d =>
      rw [radVol_Iio (Nat.succ_pos d) (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_lt_top
  spanning := iUnion_eq_univ_iff.mpr fun x => exists_nat_gt x

instance (d : ℕ) : SigmaFinite (radVol d) := (radSpan d).sigmaFinite

open scoped Pointwise in
private lemma cone_smul {r : ℝ} (hr : 0 < r) (s : Set (X d)) :
    ang ⁻¹' s ∩ {x | 0 < len x ∧ len x < r} =
      r • (ang ⁻¹' s ∩ {x | 0 < len x ∧ len x < 1}) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ang_smul (inv_pos.mpr hr),
    len_smul, abs_of_pos (inv_pos.mpr hr), mul_pos_iff_of_pos_left (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr, mul_one]

/-- Euclidean polar coordinates preservation of measure. -/
lemma measurePreserving_polar (hd : 0 < d) :
    MeasurePreserving (fun x : X d => (len x, ang x))
      volume ((radVol d).prod (area d)) := by
  have hm := (continuous_len (ι := Fin d)).measurable.prodMk measurable_ang
  refine ⟨hm, Eq.symm ?_⟩
  apply Measure.prod_eq_generateFrom
    ((borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm)
    MeasurableSpace.generateFrom_measurableSet
    isPiSystem_Iio MeasurableSpace.isPiSystem_measurableSet (radSpan d)
    (area d).toFiniteSpanningSetsIn
  rintro _ ⟨r, rfl⟩ s hs
  rw [Measure.map_apply hm (measurableSet_Iio.prod hs)]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : (fun x : X d => (len x, ang x)) ⁻¹' (Iio r ×ˢ s) =ᵐ[volume]
      (ang ⁻¹' s ∩ {x | 0 < len x ∧ len x < r} : Set (X d)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)] with x hx
    change (len x < r ∧ ang x ∈ s) = (ang x ∈ s ∧ 0 < len x ∧ len x < r)
    rw [and_iff_right (len_pos.mpr hx), and_comm]
  rw [measure_congr he]
  rcases le_or_gt r 0 with hr | hr
  · have h0 : radVol d (Iio r) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr ((ae_radVol d).mono fun x hx => (hr.trans_lt hx).not_gt)
    rw [h0, zero_mul]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact Eventually.of_forall fun _ h => (hr.trans_lt h.2.1).not_gt h.2.2
  · rw [cone_smul hr, volume.addHaar_smul_of_nonneg hr.le, Module.finrank_fin_fun,
      radVol_Iio hd hr.le, area_apply hs, ← mul_assoc _ (d : ℝ≥0∞),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ (by positivity)]

lemma measurableEmbedding_polar :
    MeasurableEmbedding (fun x : X d => (len x, ang x)) :=
  (continuous_len.measurable.prodMk measurable_ang).measurableEmbedding
    (Function.LeftInverse.injective (g := fun p : ℝ × X d => p.1 • p.2) len_smul_ang)

lemma measurePreserving_unpolar (hd : 0 < d) :
    MeasurePreserving (fun p => p.1 • p.2) ((radVol d).prod (area d)) volume := by
  have hm : Measurable (fun p : ℝ × X d => p.1 • p.2) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [← (measurePreserving_polar hd).map_eq,
    Measure.map_map hm (measurePreserving_polar hd).measurable]
  simp only [Function.comp_def, len_smul_ang]
  exact Measure.map_id

lemma integral_unpolar [NormedSpace ℝ E] (hd : 0 < d) (f : X d → E) :
    ∫ p, f (p.1 • p.2) ∂((radVol d).prod (area d)) = ∫ x, f x := by
  rw [← (measurePreserving_polar hd).integral_comp measurableEmbedding_polar]
  simp only [len_smul_ang]

lemma integrable_unpolar (hd : 0 < d) (f : X d → E) :
    Integrable (fun p => f (p.1 • p.2)) ((radVol d).prod (area d)) ↔ Integrable f := by
  rw [← (measurePreserving_polar hd).integrable_comp_emb measurableEmbedding_polar]
  simp only [Function.comp_def, len_smul_ang]

lemma integral_radVol [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ r, f r ∂(radVol d) = ∫ r in Ioi (0 : ℝ), r ^ (d-1) • f r := by
  rw [radVol, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]

lemma integral_polar [NormedSpace ℝ E] (hd : 0 < d) {f : X d → E} (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), r ^ (d-1) • ∫ x, f (r • x) ∂(area d) := by
  rw [← integral_unpolar hd, integral_prod _ ((integrable_unpolar hd f).mpr hf),
    integral_radVol]

/-! ## Coordinates with time -/

lemma volume_uncons (d : ℕ) :
    MeasurePreserving (fun x : X (d+1) => (x 0, X.tail x))
      volume (volume.prod volume) := by
  have he : (fun x : X (d+1) => (x 0, X.tail x)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext x
    apply Prod.ext rfl
    funext i
    change x i.succ = x (Fin.succAbove 0 i)
    rw [Fin.succAbove_zero_apply]
  rw [he]
  exact volume_preserving_piFinSuccAbove _ _

lemma volume_cons (d : ℕ) :
    MeasurePreserving (fun p : ℝ × X d => X.cons p.1 p.2)
      (volume.prod volume) volume :=
  MeasurePreserving.symm (X.consEquiv d).symm.toHomeomorph.toMeasurableEquiv
    (volume_uncons d)

lemma measurableEmbedding_cons (d : ℕ) :
    MeasurableEmbedding (fun p : ℝ × X d => X.cons p.1 p.2) :=
  (X.consEquiv d).toHomeomorph.measurableEmbedding

lemma areaT_cons (d : ℕ) :
    MeasurePreserving (fun p : ℝ × X d => X.cons p.1 p.2)
      (volume.prod (area d)) (areaT d) :=
  ⟨(measurableEmbedding_cons d).measurable, rfl⟩

lemma areaT_uncons (d : ℕ) :
    MeasurePreserving (fun x : X (d+1) => (x 0, X.tail x))
      (areaT d) (volume.prod (area d)) :=
  MeasurePreserving.symm (X.consEquiv d).toHomeomorph.toMeasurableEquiv (areaT_cons d)

instance (d : ℕ) : IsFiniteMeasureOnCompacts (areaT d) :=
  Measure.IsFiniteMeasureOnCompacts.map (volume.prod (area d)) (X.consEquiv d).toHomeomorph

lemma ae_areaT (d : ℕ) : ∀ᵐ x ∂(areaT d), x ∈ shellT d :=
  (Measure.quasiMeasurePreserving_snd.comp
    (areaT_uncons d).quasiMeasurePreserving).ae (ae_area d)

lemma integrable_areaT {f : X (d+1) → E} (hc : ContinuousOn f (shellT d))
    (T : ℝ) (hT : ∀ x ∈ shellT d, T < |x 0| → f x = 0) :
    Integrable f (areaT d) := by
  let s := {x ∈ shellT d | x 0 ∈ Icc (-T) T}
  have hs : IsCompact s := isCompact_shellT d isCompact_Icc
  have hi : IntegrableOn f s (areaT d) :=
    (hc.mono (fun _ h => h.1)).integrableOn_compact hs
  refine ((integrable_indicator_iff hs.measurableSet).mpr hi).congr ?_
  filter_upwards [ae_areaT d] with x hx
  rcases le_or_gt |x 0| T with h | h
  · exact indicator_of_mem (show x ∈ s from ⟨hx, abs_le.mp h⟩) f
  · rw [indicator_of_notMem (show x ∉ s from fun h' => h.not_ge (abs_le.mpr h'.2)), hT x hx h]

lemma integral_cons [NormedSpace ℝ E] {f : X (d+1) → E}
    (hf : Integrable f) :
    ∫ x, f x = ∫ t, ∫ x, f (X.cons t x) :=
  (hf.hasIntegral.comp (volume_cons d)).left.eq.symm

lemma integral_cons_symm [NormedSpace ℝ E] {f : X (d+1) → E}
    (hf : Integrable f) :
    ∫ x, f x = ∫ x, ∫ t, f (X.cons t x) :=
  (hf.hasIntegral.comp (volume_cons d)).right.eq.symm

lemma integral_areaT [NormedSpace ℝ E] {f : X (d+1) → E}
    (hf : Integrable f (areaT d)) :
    ∫ x, f x ∂(areaT d) = ∫ t, ∫ x, f (X.cons t x) ∂(area d) :=
  (hf.hasIntegral.comp (areaT_cons d)).left.eq.symm

lemma integral_areaT_symm [NormedSpace ℝ E] {f : X (d+1) → E}
    (hf : Integrable f (areaT d)) :
    ∫ x, f x ∂(areaT d) = ∫ x, ∫ t, f (X.cons t x) ∂volume ∂(area d) :=
  (hf.hasIntegral.comp (areaT_cons d)).right.eq.symm

/-- Spatial scaling. -/
def scaleTail (r : ℝ) (x : X (d+1)) : X (d+1) := X.cons (x 0) (r • X.tail x)

@[simp] lemma scaleTail_head (r : ℝ) (x : X (d+1)) : scaleTail r x 0 = x 0 := X.cons_zero _ _

@[simp] lemma scaleTail_tail (r : ℝ) (x : X (d+1)) : X.tail (scaleTail r x) = r • X.tail x :=
  X.tail_cons _ _

/-- Spatial polar coordinates: `(t,x)` to `(r,(t,ω))`. -/
def polarT (x : X (d+1)) : ℝ × X (d+1) :=
  (len (X.tail x), X.cons (x 0) (ang (X.tail x)))

lemma measurePreserving_polarT (hd : 0 < d) :
    MeasurePreserving polarT volume ((radVol d).prod (areaT d)) := by
  let t := (volume : Measure ℝ)
  let r := radVol d
  let a := area d
  have h₁ := ((MeasurePreserving.id t).prod (measurePreserving_polar hd)).comp (volume_uncons d)
  have h₂ := ((measurePreserving_prodAssoc t r a).symm _).comp h₁
  have h₃ := (Measure.measurePreserving_swap.prod (MeasurePreserving.id a)).comp h₂
  have h₄ := (measurePreserving_prodAssoc r t a).comp h₃
  exact ((MeasurePreserving.id r).prod (areaT_cons d)).comp h₄

lemma scaleTail_polarT (x : X (d+1)) : scaleTail (polarT x).1 (polarT x).2 = x := by
  simp only [polarT, scaleTail, X.tail_cons, X.cons_zero, len_smul_ang, X.cons_tail]

lemma measurableEmbedding_polarT (d : ℕ) :
    MeasurableEmbedding (polarT : X (d+1) → ℝ × X (d+1)) := by
  have hm : Measurable (polarT : X (d+1) → ℝ × X (d+1)) := by unfold polarT; fun_prop
  exact hm.measurableEmbedding (Function.LeftInverse.injective
    (g := fun p : ℝ × X (d+1) => scaleTail p.1 p.2) scaleTail_polarT)

lemma integrable_unpolarT (hd : 0 < d) (f : X (d+1) → E) :
    Integrable (fun p => f (scaleTail p.1 p.2)) ((radVol d).prod (areaT d)) ↔ Integrable f := by
  rw [← (measurePreserving_polarT hd).integrable_comp_emb (measurableEmbedding_polarT d)]
  simp only [Function.comp_def, scaleTail_polarT]

lemma integral_unpolarT [NormedSpace ℝ E] (hd : 0 < d) (f : X (d+1) → E) :
    ∫ p, f (scaleTail p.1 p.2) ∂((radVol d).prod (areaT d)) = ∫ x, f x := by
  rw [← (measurePreserving_polarT hd).integral_comp (measurableEmbedding_polarT d)]
  simp only [scaleTail_polarT]

lemma integral_polarT [NormedSpace ℝ E] (hd : 0 < d) {f : X (d+1) → E} (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), r ^ (d-1) • ∫ x, f (scaleTail r x) ∂(areaT d) := by
  rw [← integral_unpolarT hd, integral_prod _ ((integrable_unpolarT hd f).mpr hf),
    integral_radVol]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

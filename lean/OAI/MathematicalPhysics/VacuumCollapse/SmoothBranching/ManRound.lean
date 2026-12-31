module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Round area and polar integration

For applications e.g. to waves. Ambient sphere measure (actual surface
area, not normalized), adapted to coordinate `V n` with sup norm and
Euclidean `rad`. `Round.split`, `Round.polar`: split volume by radius and
direction and rejoin, as measure equalities. See also `integral_polar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology
local notation "π" => Real.pi

/-- Euclidean surface area via solid angles. -/
def roundArea (n : ℕ) : Measure (V n) :=
  (n : ℝ≥0∞) • ((volume.restrict (rad ⁻¹' Iio 1)).map dir)

/-- Positive radial measure in polar integration, `r^(n-1) dr`. -/
def radialLaw (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (r ^ (n - 1))

namespace Round

variable {n : ℕ}

lemma meas_rad : Measurable (rad : V n → ℝ) :=
  continuous_rad.measurable

lemma meas_dir : Measurable (dir : V n → V n) :=
  meas_rad.inv.smul measurable_id

lemma area_apply {s} (hs : MeasurableSet s) :
    roundArea n s = n * volume ((rad ⁻¹' Iio 1) ∩ dir ⁻¹' s) := by
  rw [roundArea, Measure.smul_apply, Measure.map_apply meas_dir hs,
    Measure.restrict_apply (meas_dir hs), inter_comm]
  rfl

lemma area_univ :
    roundArea n univ = n * volume (rad ⁻¹' Iio 1 : Set (V n)) := by
  rw [area_apply MeasurableSet.univ, preimage_univ, inter_univ]

private lemma vol_lt_top (a : ℝ) : volume (rad ⁻¹' Iio a : Set (V n)) < ∞ :=
  (measure_mono (preimage_mono Iio_subset_Iic_self)).trans_lt
    (isCompact_rad_le a).measure_lt_top

instance : IsFiniteMeasure (roundArea n) :=
  ⟨by rw [area_univ]; exact ENNReal.mul_lt_top (by simp) (vol_lt_top _)⟩

lemma ae_unit : ∀ᵐ x ∂roundArea n, rad x = 1 := by
  cases n with
  | zero => simp [roundArea]
  | succ n =>
    have m : MeasurableSet {x : V (n + 1) | ¬ rad x = 1} :=
      (measurableSet_eq_fun meas_rad measurable_const).compl
    rw [ae_iff, area_apply m]
    have z : volume ((rad ⁻¹' Iio 1) ∩ dir ⁻¹' {x : V (n + 1) | ¬ rad x = 1}) = 0 :=
      measure_mono_null (t := {0}) (fun _ hx ↦ by
        rw [mem_singleton_iff]
        exact not_not.mp fun hn ↦ hx.2 (rad_dir hn)) (measure_singleton _)
    rw [z, mul_zero]

private lemma ball_transfer :
    volume (rad ⁻¹' Iio 1 : Set (V n)) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [← (PiLp.volume_preserving_toLp _).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs, ← sq, rad, dotProduct, mem_Iio]

lemma area_two : roundArea 2 univ = ENNReal.ofReal (2 * π) := by
  rw [area_univ, ball_transfer, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma area_three : roundArea 3 univ = ENNReal.ofReal (4 * π) := by
  rw [area_univ, ball_transfer, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

lemma area_two_real : (roundArea 2).real univ = 2 * π := by
  rw [measureReal_def, area_two, ENNReal.toReal_ofReal (by positivity)]

lemma area_three_real : (roundArea 3).real univ = 4 * π := by
  rw [measureReal_def, area_three, ENNReal.toReal_ofReal (by positivity)]

/-- Integrability criterion on the sphere. -/
lemma integrable {E : Type*} [NormedAddCommGroup E] {f : V n → E}
    (hf : ContinuousOn f {x | rad x = 1}) : Integrable f (roundArea n) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (show {x | rad x = 1} ∈ ae (roundArea n)
    from ae_unit)]
  exact hf.integrableOn_compact (isCompact_rad_eq _)

lemma radial_ae : ∀ᵐ r ∂radialLaw n, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma radial_Iio' {a : ℝ} (ha : 0 ≤ a) :
    radialLaw n (Iio a) =
      ENNReal.ofReal (a ^ (n - 1 + 1) / (↑(n - 1 : ℕ) + 1)) := by
  rw [radialLaw, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha, integral_pow, zero_pow (by simp), sub_zero]
  · exact (continuous_id.pow _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ pow_nonneg hx.1.le _

lemma radial_Iio [NeZero n] {a : ℝ} (ha : 0 ≤ a) :
    radialLaw n (Iio a) = ENNReal.ofReal (a ^ n / n) := by
  rw [radial_Iio' ha, ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]

private def radial_spans (n) :
    (radialLaw n).FiniteSpanningSetsIn (range Iio) where
  set i := Iio i
  set_mem i := mem_range_self _
  finite i := by rw [radial_Iio' (Nat.cast_nonneg _)]; exact ENNReal.ofReal_lt_top
  spanning := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_gt x)

instance : SigmaFinite (radialLaw n) :=
  (radial_spans n).sigmaFinite

section
variable [NeZero n]

open scoped Pointwise in
private lemma cone (a : ℝ) {s : Set (V n)} (hs : MeasurableSet s) :
    volume ((rad ⁻¹' Iio a) ∩ dir ⁻¹' s) = radialLaw n (Iio a) * roundArea n s := by
  rcases le_or_gt a 0 with ha | ha
  · have rz : radialLaw n (Iio a) = 0 :=
      measure_mono_null (t := (Ioi 0)ᶜ) (fun _ hx ↦ not_lt_of_ge (le_trans (le_of_lt hx) ha))
        radial_ae
    have empty : (rad ⁻¹' Iio a : Set (V n)) = ∅ :=
      eq_empty_of_forall_notMem fun x ↦ not_lt_of_ge (ha.trans (rad_nonneg x))
    rw [rz, zero_mul, empty, empty_inter, measure_empty]
  have eq : (rad ⁻¹' Iio a) ∩ dir ⁻¹' s = a • ((rad ⁻¹' Iio 1) ∩ dir ⁻¹' s) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    simp only [mem_inter_iff, mem_preimage, mem_Iio, dir_smul (inv_pos.mpr ha), rad_smul,
      abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha, mul_one]
  have dim : Module.finrank ℝ (V n) = n := by simp [V]
  have npos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [eq, Measure.addHaar_smul, dim, abs_of_nonneg (pow_nonneg ha.le _), radial_Iio ha.le,
    area_apply hs, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ npos.ne']

open MeasurableSpace in
lemma split :
    MeasurePreserving (fun x ↦ (rad x, dir x)) volume ((radialLaw n).prod (roundArea n)) where
  measurable := meas_rad.prodMk meas_dir
  map_eq := by
    symm
    refine Measure.prod_eq_generateFrom (borel_eq_generateFrom_Iio ℝ).symm
      generateFrom_measurableSet isPiSystem_Iio isPiSystem_measurableSet
      (radial_spans _) (Measure.toFiniteSpanningSetsIn _) ?_
    rintro _ ⟨a, rfl⟩ s hs
    rw [Measure.map_apply (meas_rad.prodMk meas_dir) (measurableSet_Iio.prod hs)]
    exact cone a hs

lemma polar :
    MeasurePreserving (fun p ↦ p.1 • p.2) ((radialLaw n).prod (roundArea n)) volume where
  measurable := measurable_fst.smul measurable_snd
  map_eq := by
    have m : Measurable (fun p : ℝ × V n ↦ p.1 • p.2) := measurable_fst.smul measurable_snd
    rw [← split.map_eq, Measure.map_map m split.measurable]
    simp [Function.comp_def, Measure.map_id']

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_radial (f : ℝ → E) :
    (∫ r, f r ∂radialLaw n) = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • f r := by
  rw [radialLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]

lemma integral_polar [NeZero n] {f : V n → E} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ∫ θ, f (r • θ) ∂roundArea n := by
  have h := polar (n := n)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hf.1)]
  rw [integral_prod _ ?_, integral_radial]
  exact h.integrable_comp_of_integrable hf

section

variable (L : V n →ₗ[ℝ] V n) (hL : ∀ x, rad (L x) = rad x)

include hL

private lemma pre_ball :
    L ⁻¹' (rad ⁻¹' Iio 1) = rad ⁻¹' Iio 1 := by
  ext x
  simp only [mem_preimage, hL]

lemma orthogonal_volume : MeasurePreserving L volume volume := by
  have m : Measurable L := L.continuous_of_finiteDimensional.measurable
  have unit : IsUnit L := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rwa [← rad_eq_zero, ← hL, rad_eq_zero]
  have det : L.det ≠ 0 := (unit.map LinearMap.det).ne_zero
  have eq := Measure.map_linearMap_addHaar_eq_smul_addHaar volume det
  let U : Set (V n) := rad ⁻¹' Iio 1
  have op : IsOpen U := isOpen_Iio.preimage continuous_rad
  have pos : 0 < volume U := op.measure_pos volume ⟨0, by simp [U]⟩
  have coef : ENNReal.ofReal |L.det⁻¹| = 1 := by
    rw [← ENNReal.mul_left_inj pos.ne' (vol_lt_top _).ne, one_mul,
      ← smul_eq_mul, ← Measure.smul_apply, ← eq, Measure.map_apply m op.measurableSet,
      pre_ball L hL]
  exact ⟨m, by rw [eq, coef, one_smul]⟩

lemma orthogonal : MeasurePreserving L (roundArea n) (roundArea n) := by
  have h := (orthogonal_volume L hL).restrict_preimage (s := rad ⁻¹' Iio 1)
    (meas_rad measurableSet_Iio)
  rw [pre_ball L hL] at h
  have twist : L ∘ dir = dir ∘ L := by
    ext
    simp only [Function.comp_apply, dir, map_smul, hL]
  rw [roundArea]
  apply MeasurePreserving.smul_measure
  refine ⟨h.measurable, ?_⟩
  rw [Measure.map_map h.measurable meas_dir, twist, ← Measure.map_map meas_dir h.measurable,
    h.map_eq]

end

lemma area_nhds_pos [NeZero n] {x : V n} (hx : rad x = 1)
    {s} (hs : s ∈ 𝓝 x) : 0 < roundArea n s := by
  obtain ⟨u, hu, op, hm⟩ := mem_nhds_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hu)
  let y := (1 / 2 : ℝ) • x
  have hy : rad y = 1 / 2 := by rw [rad_smul, hx]; norm_num
  have ne := rad_pos_iff.mp (show 0 < rad y by rw [hy]; norm_num)
  have hd : dir y = x := by rw [dir_smul (by norm_num : (0 : ℝ) < 1 / 2), dir_eq hx]
  rw [area_apply op.measurableSet]
  refine ENNReal.mul_pos (by exact_mod_cast NeZero.ne n) (?_ : 0 < volume _).ne'
  apply Measure.measure_pos_of_mem_nhds _ (x := y)
  exact inter_mem (continuous_rad.continuousAt (gt_mem_nhds (by rw [hy]; norm_num)))
    ((differentiableAt_dir ne).continuousAt (op.mem_nhds (hd.symm ▸ hm)))

lemma area_submodule {s : Submodule ℝ (V n)} (h : s ≠ ⊤) :
    roundArea n (s : Set (V n)) = 0 := by
  rw [area_apply s.closed_of_finiteDimensional.measurableSet]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule volume s h))
  intro x hx
  rw [← rad_smul_dir x]
  exact s.smul_mem _ hx.2

lemma nullSingleton (hn : 1 < n) : NullSingletonClass (roundArea n) where
  measure_singleton x := by
    classical
    refine measure_mono_null (Submodule.subset_span (R := ℝ)) (area_submodule ?_)
    intro he
    have dim := finrank_span_le_card (R := ℝ) {x}
    rw [he] at dim
    have : n ≤ 1 := by simpa [V] using dim
    exact hn.not_ge this

instance : NullSingletonClass (roundArea 2) := nullSingleton (by decide)
instance : NullSingletonClass (roundArea 3) := nullSingleton (by decide)

end Round

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

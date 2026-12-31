module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Area measure on the bundled sphere

Round area on `sph n`, normalized as on the ambient sphere
(`roundArea`); and a corresponding probability measure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
local notation "π" => Real.pi

def area (n : ℕ) : Measure (sph n) := (roundArea (n+1)).comap incl

def prob (n : ℕ) : Measure (sph n) := (area n univ)⁻¹ • area n

variable {n : ℕ}

lemma me_incl : MeasurableEmbedding (incl (n := n)) := by
  have h : Continuous (incl (n := n)) := continuous_subtype_val
  exact (h.isClosedEmbedding Subtype.val_injective).measurableEmbedding

lemma mp_incl : MeasurePreserving incl (area n) (roundArea (n+1)) := by
  refine ⟨me_incl.measurable, ?_⟩
  rw [area, me_incl.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [Round.ae_unit] with x hx
  exact ⟨⟨x, by rw [← rad_sq, hx, one_pow]⟩, rfl⟩

lemma area_apply (s : Set (sph n)) : area n s = roundArea (n+1) (incl '' s) :=
  me_incl.comap_apply _ s

lemma area_univ : area n univ = roundArea (n+1) univ :=
  mp_incl.measure_preimage MeasurableSet.univ.nullMeasurableSet

instance : IsFiniteMeasure (area n) := ⟨by rw [area_univ]; exact measure_lt_top _ _⟩

instance : (area n).IsOpenPosMeasure where
  open_pos U hU h := by
    obtain ⟨V, hV, rfl⟩ := (isOpen_induced_iff (f := incl)).mp hU
    obtain ⟨x, hx⟩ := h
    rw [mp_incl.measure_preimage hV.measurableSet.nullMeasurableSet]
    exact (Round.area_nhds_pos (rad_incl x) (hV.mem_nhds hx)).ne'

lemma area_univ_pos : 0 < area n univ := isOpen_univ.measure_pos _ univ_nonempty

instance [NeZero n] : NullSingletonClass (area n) where
  measure_singleton x := by
    have := NeZero.ne n
    have := Round.nullSingleton (n := n+1) (by omega)
    rw [area_apply, image_singleton, measure_singleton]

instance : IsProbabilityMeasure (prob n) where
  measure_univ := ENNReal.inv_mul_cancel area_univ_pos.ne' (measure_ne_top _ _)

instance : (prob n).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

instance [NeZero n] : NullSingletonClass (prob n) where
  measure_singleton x := by rw [prob, Measure.smul_apply, measure_singleton, smul_zero]

lemma mp_area_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → sph n} :
    MeasurePreserving f μ (area n) ↔ MeasurePreserving (incl ∘ f) μ (roundArea (n+1)) := by
  refine ⟨fun hf => mp_incl.comp hf, fun hf => ?_⟩
  have hm := me_incl.measurable_comp_iff.mp hf.measurable
  exact ⟨hm, me_incl.map_injective (by
    rw [Measure.map_map me_incl.measurable hm, hf.map_eq, mp_incl.map_eq])⟩

lemma mp_orthogonal (L : V (n+1) →ₗ[ℝ] V (n+1)) (hL : ∀ x, rad (L x) = rad x)
    {f : sph n → sph n} (hf : ∀ x, incl (f x) = L (incl x)) :
    MeasurePreserving f (area n) (area n) := by
  rw [mp_area_iff, show incl ∘ f = L ∘ incl from funext hf]
  exact (Round.orthogonal L hL).comp mp_incl

lemma area_two : area 2 univ = ENNReal.ofReal (4 * π) :=
  area_univ.trans Round.area_three

lemma area_three : area 3 univ = ENNReal.ofReal (2 * π ^ 2) := by
  have ball :
      volume (rad ⁻¹' Iio 1 : Set (V 4)) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    -- As for the lower-dimensional cases in Round.
    rw [← (PiLp.volume_preserving_toLp _).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, sq_abs, ← sq, rad, dotProduct, mem_Iio]
  rw [area_univ, Round.area_univ, ball,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
    ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [Nat.factorial]
  ring

lemma area_two_real : (area 2).real univ = 4 * π := by
  rw [measureReal_def, area_two, ENNReal.toReal_ofReal (by positivity)]

lemma area_three_real : (area 3).real univ = 2 * π ^ 2 := by
  rw [measureReal_def, area_three, ENNReal.toReal_ofReal (by positivity)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

module

public import OAI.Geometry.PlaneColoring.Basic
import Mathlib

@[expose] public section

namespace OAI

noncomputable section

open MeasureTheory

namespace Problem160

@[continuity, fun_prop]
theorem continuous_circleDir : Continuous circleDir := by
  unfold circleDir
  fun_prop

@[fun_prop]
theorem measurable_circleDir : Measurable circleDir :=
  continuous_circleDir.measurable

instance normalizedAngleMeasure_isProbabilityMeasure :
    IsProbabilityMeasure normalizedAngleMeasure where
  measure_univ := by
    have hpos : 0 < (2 : ℝ) * Real.pi := by positivity
    simp only [normalizedAngleMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
      ENNReal.ofReal_ne_top

instance circleMeasure_isProbabilityMeasure : IsProbabilityMeasure circleMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map circleDir normalizedAngleMeasure))

@[simp]
theorem norm_circleDir (t : ℝ) : ‖circleDir t‖ = 1 := by
  have h : ‖circleDir t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [circleDir, Fin.sum_univ_two]
  nlinarith [norm_nonneg (circleDir t)]

theorem ae_circleMeasure_norm : ∀ᵐ u ∂circleMeasure, ‖u‖ = 1 := by
  unfold circleMeasure
  rw [ae_map_iff measurable_circleDir.aemeasurable]
  · exact Filter.Eventually.of_forall norm_circleDir
  · exact isClosed_eq continuous_norm continuous_const |>.measurableSet

theorem ae_weakPairMeasure_unit (R : ℝ) :
    ∀ᵐ p ∂weakPairMeasure R, ‖p.2‖ = 1 := by
  exact Measure.quasiMeasurePreserving_snd.ae ae_circleMeasure_norm

theorem weakMeasurableColoring_of_aemeasurable_proper {k : ℕ}
    (c : Plane → Fin k) (hc : AEMeasurable c volume)
    (hproper : ∀ x y : Plane, dist x y = 1 → c x ≠ c y) :
    WeakMeasurableColoring k := by
  refine ⟨c, hc, ?_⟩
  intro R hR
  apply Finset.sum_eq_zero
  intro i hi
  apply measure_mono_null (t := {p : Plane × Plane | ‖p.2‖ ≠ 1})
  · intro p hp hnorm
    have hd : dist p.1 (p.1 + p.2) = 1 := by
      simpa [dist_eq_norm] using hnorm
    exact hproper _ _ hd (hp.1.trans hp.2.symm)
  · exact ae_iff.mp (ae_weakPairMeasure_unit R)

end Problem160

namespace Geometry.PlaneColoring

open Problem160 Filter

/-- The first coordinate is a base point and the second is a displacement.
They are measured by area and normalized arc length, respectively. -/
def unitPairMeasure : Measure (Plane × Plane) :=
  volume.prod circleMeasure

variable {k : ℕ}

def monochromaticUnitPairs (c : Plane → Fin k) : Set (Plane × Plane) :=
  {p | ‖p.2‖ = 1 ∧ c p.1 = c (p.1 + p.2)}

theorem nullMeasurableSet_monochromaticUnitPairs {c : Plane → Fin k}
    (hc : AEMeasurable c volume) :
    NullMeasurableSet (monochromaticUnitPairs c) unitPairMeasure := by
  have hsum : Measure.QuasiMeasurePreserving (fun p => p.1 + p.2) unitPairMeasure volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_add_prod volume circleMeasure).quasiMeasurePreserving
  exact (measurableSet_eq_fun measurable_snd.norm measurable_const).nullMeasurableSet.inter
    (nullMeasurableSet_eq_fun (hc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hc.comp_quasiMeasurePreserving hsum))

/-- A property holding almost everywhere on the circle holds at `circleDir θ`
for almost every real angle, by periodicity. -/
theorem ae_circleDir_of_ae_circleMeasure {P : Plane → Prop}
    (h : ∀ᵐ u ∂circleMeasure, P u) : ∀ᵐ θ : ℝ, P (circleDir θ) := by
  let τ := 2 * Real.pi
  have hdir : MeasurePreserving circleDir normalizedAngleMeasure circleMeasure :=
    ⟨measurable_circleDir, rfl⟩
  have h₀ := hdir.quasiMeasurePreserving.ae h
  rw [normalizedAngleMeasure,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
    ae_restrict_iff' measurableSet_Ico] at h₀
  have hall : ∀ᵐ θ : ℝ, ∀ m : ℤ, θ + m • τ ∈ Set.Ico 0 τ → P (circleDir (θ + m • τ)) :=
    ae_all_iff.mpr fun m =>
      (measurePreserving_add_right volume (m • τ)).quasiMeasurePreserving.ae h₀
  filter_upwards [hall] with θ hθ
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico (show 0 < τ by positivity) θ 0).exists
  rw [zero_add] at hm
  simpa only [circleDir, τ, zsmul_eq_mul, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi] using hθ m hm

private def rotate (θ : ℝ) (x : Plane) : Plane :=
  let e := Complex.orthonormalBasisOneI.repr
  e (Complex.exp (θ * Complex.I) * e.symm x)

private theorem exists_angle_of_dist_eq_one {x y : Plane} (hxy : dist x y = 1) :
    ∃ t : ℝ, ∀ θ : ℝ, circleDir (θ + t) = rotate θ y - rotate θ x := by
  let e := Complex.orthonormalBasisOneI.repr
  let z := e.symm y - e.symm x
  have hz : ‖z‖ = 1 := by
    unfold z
    rwa [← map_sub, e.symm.norm_map, ← dist_eq_norm, dist_comm]
  have hexp : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have hdir (t : ℝ) : circleDir t = e (Complex.exp (t * Complex.I)) := by
    unfold e
    rw [circleDir, ← WithLp.toLp_ofLp 2 (Complex.orthonormalBasisOneI.repr _),
      Complex.orthonormalBasisOneI_repr_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨z.arg, fun θ => ?_⟩
  simp only [rotate, hdir, Complex.ofReal_add, add_mul, Complex.exp_add, hexp]
  rw [← map_sub, ← mul_sub]

/-- If the monochromatic unit pairs have measure zero, there exists a coloring
with the same palette which is proper on every unit pair. -/
theorem properColoring_of_measure_monochromaticUnitPairs_eq_zero {c : Plane → Fin k}
    (hz : unitPairMeasure (monochromaticUnitPairs c) = 0) : ProperColoring k := by
  have hne : ∀ᵐ p ∂unitPairMeasure, c p.1 ≠ c (p.1 + p.2) := by
    have hlen : ∀ᵐ p ∂unitPairMeasure, ‖p.2‖ = 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_circleMeasure_norm
    have hnot : ∀ᵐ p ∂unitPairMeasure, p ∉ monochromaticUnitPairs c := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hlen, hnot] with p hunit hp
    exact fun he => hp ⟨hunit, he⟩
  have hgood : ∀ᵐ θ : ℝ, ∀ᵐ x : Plane, c x ≠ c (x + circleDir θ) :=
    ae_circleDir_of_ae_circleMeasure
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hne))
  -- For each fixed edge, almost every rotation followed by almost every translation
  -- separates its endpoints. A cluster point satisfies all edge constraints simultaneously.
  let F := map (fun p : ℝ × Plane => fun x => c (p.2 + rotate p.1 x))
    ((ae volume).curry (ae volume))
  have : F.NeBot := by
    unfold F
    rw [← frequently_true_iff_neBot, frequently_map, frequently_curry_iff]
    exact Frequently.of_forall fun _ => Frequently.of_forall fun _ => trivial
  obtain ⟨d, hd⟩ := exists_clusterPt_of_compactSpace F
  refine ⟨d, fun x y hxy => ?_⟩
  have hsep : {d' | d' x ≠ d' y} ∈ F := by
    refine eventually_map.mpr (eventually_curry_iff.mpr ?_)
    obtain ⟨t, ht⟩ := exists_angle_of_dist_eq_one hxy
    filter_upwards [(measurePreserving_add_right volume t).quasiMeasurePreserving.ae hgood]
      with θ hθ
    filter_upwards [(measurePreserving_add_right volume (rotate θ x)).quasiMeasurePreserving.ae hθ]
      with z hz'
    simpa only [ht, add_assoc, add_sub_cancel] using hz'
  have heval : Continuous (fun d' : Plane → Fin k => (d' x, d' y)) :=
    (continuous_apply x).prodMk (continuous_apply y)
  have hclosed := (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage heval
  exact hclosed.closure_subset (hd.mem_closure_of_mem _ hsep)

abbrev UnitCircle := Metric.sphere (0 : Plane) 1

/-- Normalized arc length on the unit circle. -/
def circleArcMeasure : Measure UnitCircle :=
  normalizedAngleMeasure.map (fun t => ⟨circleDir t, mem_sphere_zero_iff_norm.mpr
    (norm_circleDir t)⟩)

instance : IsProbabilityMeasure circleArcMeasure := by
  unfold circleArcMeasure
  infer_instance

theorem measurePreserving_val_circleArcMeasure :
    MeasurePreserving Subtype.val circleArcMeasure circleMeasure where
  measurable := measurable_subtype_coe
  map_eq := Measure.map_map measurable_subtype_coe measurable_circleDir.subtype_mk

end Geometry.PlaneColoring

end

end OAI

module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Tilt
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set
open scoped ENNReal

theorem normalizer_pos (n : ℕ) : 0 < normalizer n :=
  lt_of_lt_of_le (by positivity) (normalizer_lower n)

variable {ι : Type} [Fintype ι]

theorem dens_pos (ι : Type) [Fintype ι] {r : ℝ} (hr : 0 < r) : 0 < dens ι r :=
  div_pos (normalizer_pos _) (pow_pos hr _)

theorem angular_ac : angular ι ≪ volume := withDensity_absolutelyContinuous _ _

theorem angular_lower {s : Set (Slope ι)} (hs : MeasurableSet s) (R : ℝ) (hR : 0 < R)
    (h : ∀ x ∈ s, radius (dir x) ≤ R) :
    dens ι R * volume.real s ≤ (angular ι).real s := by
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,
    ofReal_measureReal (measure_ne_top _ _), angular, withDensity_apply _ hs,
    ENNReal.ofReal_mul (dens_pos _ hR).le]
  calc
    _ ≤ ENNReal.ofReal (dens ι R) * volume s := by
      gcongr
      exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ _ in s, ENNReal.ofReal (dens ι R) := (setLIntegral_const s _).symm
    _ ≤ _ := setLIntegral_mono' hs fun x hx =>
      ENNReal.ofReal_le_ofReal (dens_antitone _
        (zero_lt_one.trans_le (one_le_radius_dir _)) (h x hx))

theorem angular_upper {s : Set (Slope ι)} (hs : MeasurableSet s) (hs' : volume s ≠ ∞)
    (R : ℝ) (hR : 0 < R) (h : ∀ x ∈ s, R ≤ radius (dir x)) :
    (angular ι).real s ≤ dens ι R * volume.real s := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dens_pos _ hR).le measureReal_nonneg),
    ofReal_measureReal (measure_ne_top _ _), angular, withDensity_apply _ hs,
    ENNReal.ofReal_mul (dens_pos _ hR).le, ofReal_measureReal hs', ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (dens_antitone _ hR (h x hx))

theorem Sector.mass_pos (K : Sector ι) : 0 < K.mass := by
  obtain ⟨x,hx,h⟩ := K.compact.exists_isMaxOn K.nonempty
    (show Continuous (fun x => radius (dir x)) by fun_prop).continuousOn
  have r := zero_lt_one.trans_le (one_le_radius_dir x)
  apply lt_of_lt_of_le _ (angular_lower K.compact.measurableSet _ r (fun y hy => h hy))
  refine mul_pos (dens_pos _ r) ?_
  exact ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume K.solid).trans_le
      (measure_mono interior_subset))) K.compact.measure_lt_top.ne

theorem Sector.mass_le (K : Sector ι) : K.mass ≤ 1 := measureReal_le_one

theorem angular_frontier {s : Set (Slope ι)} (hs : Convex ℝ s) :
    angular ι (frontier s) = 0 :=
  angular_ac (hs.addHaar_frontier _)

theorem normalizer_upper (ι : Type) [Fintype ι] :
    normalizer (dim ι) ≤ (dim ι : ℝ) ^ (dim ι + 1) := by
  have hd : (1:ℝ) ≤ dim ι := by simp [dim]
  have h := angular_lower (s := Icc (0 : Slope ι) 1) measurableSet_Icc (dim ι)
    (zero_lt_one.trans_le hd) (by
      intro x hx
      refine le_of_sq_le_sq ?_ (zero_le_one.trans hd)
      rw [radius_sq]
      calc
        _ ≤ ∑ _ : Option ι, (1 : ℝ)^2 := by
          refine Finset.sum_le_sum ?_
          rintro (_|i) _
          · exact le_rfl
          · exact pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
        _ = dim ι := by simp [dim]
        _ ≤ _ := by nlinarith)
  have h' := h.trans measureReal_le_one
  rw [Measure.real, Real.volume_Icc_pi] at h'
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one,
    ENNReal.toReal_one, mul_one, dens] at h'
  exact (div_le_one (pow_pos (zero_lt_one.trans_le hd) _)).mp h'

end OAI.NumberTheory.EllipticRank.Wind

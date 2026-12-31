module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Basic facts about intensity Λ: density, measure class, finiteness and dilation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Module

def intensityConst (n : ℕ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) - 1) / 2)

theorem intensityConst_pos (n : ℕ) : 0 < intensityConst n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Density, with value zero at zero. -/
def ΛDensity (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (intensityConst (finrank ℝ E) / ‖z‖ ^ (finrank ℝ E + 1))

theorem ΛDensity_pos {z : E} (hz : z ≠ 0) : 0 < ΛDensity z :=
  ENNReal.ofReal_pos.mpr (div_pos (intensityConst_pos _) (pow_pos (norm_pos_iff.mpr hz) _))

@[simp] theorem ΛDensity_zero : ΛDensity (0 : E) = 0 := by simp [ΛDensity]

theorem measurable_ΛDensity [MeasurableSpace E] [BorelSpace E] :
    Measurable (ΛDensity (E := E)) := by unfold ΛDensity; fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Λ_eq_withDensity : Λ E = volume.withDensity ΛDensity := rfl

instance : SigmaFinite (Λ E) := by unfold Λ; dsimp; infer_instance

theorem Λ_apply (s : Set E) : Λ E s = ∫⁻ z in s, ΛDensity z :=
  withDensity_apply' _ _

theorem Λ_ac : Λ E ≪ volume := withDensity_absolutelyContinuous _ _

theorem ac_Λ [Nontrivial E] : volume ≪ Λ E := by
  apply withDensity_absolutelyContinuous' measurable_ΛDensity.aemeasurable
  have : ∀ᵐ z : E ∂volume, z ≠ 0 := by simp [ae_iff]
  exact this.mono fun _ hz => (ΛDensity_pos hz).ne'

theorem ae_Λ [Nontrivial E] : ae (Λ E) = ae volume :=
  le_antisymm Λ_ac.ae_le ac_Λ.ae_le

instance [Nontrivial E] : Measure.IsOpenPosMeasure (Λ E) :=
  ac_Λ.isOpenPosMeasure

theorem Λ_zero_of_subsingleton [Subsingleton E] : Λ E = 0 := by
  have : ΛDensity (E := E) = 0 := by
    ext z
    rw [Subsingleton.elim z 0, ΛDensity_zero, Pi.zero_apply]
  rw [Λ_eq_withDensity, this, withDensity_zero]

instance : NullSingletonClass (Λ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h => rw [Λ_zero_of_subsingleton]; exact ⟨fun _ => rfl⟩
  | inr h => exact ⟨fun _ => Λ_ac (measure_singleton _)⟩

theorem Λ_lt_top {s : Set E} (hs : 0 ∉ closure s) : Λ E s < ∞ := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0
    (mem_compl hs)
  let n := finrank ℝ E + 1
  let C := intensityConst (finrank ℝ E)
  have hC : 0 < C := intensityConst_pos _
  have hn : (finrank ℝ E : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
  have hi : Integrable (fun z : E => C * (1 + r⁻¹)^n * (1 + ‖z‖)^(-(n : ℝ)))
      (volume.restrict (closure s)) :=
    ((integrable_one_add_norm hn).const_mul _).restrict
  refine (measure_mono subset_closure).trans_lt ?_
  rw [Λ_apply]
  refine lt_of_le_of_lt (setLIntegral_mono' isClosed_closure.measurableSet ?_)
    hi.lintegral_lt_top
  intro z hz
  have hrz : r ≤ ‖z‖ := not_lt.mp fun he =>
    h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hz
  have hz' : 0 < ‖z‖ := hr.trans_le hrz
  apply ENNReal.ofReal_le_ofReal
  change C / ‖z‖ ^ n ≤ _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, one_mul, add_comm 1, ← div_eq_inv_mul]
  simpa using add_le_add (le_refl ‖z‖) ((one_le_div hr).mpr hrz)

/-- Dilation of any measure given by density. Also used for Gaussian mixtures. -/
theorem map_smul_withDensity {f : E → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun z => r • z) (volume.withDensity f) =
      volume.withDensity (fun z => ENNReal.ofReal ((|r| ^ finrank ℝ E)⁻¹) * f (r⁻¹ • z)) := by
  let g := fun z => f (r⁻¹ • z)
  have hg : Measurable g := by unfold g; fun_prop
  have hm : Measurable (fun z : E => r • z) := by fun_prop
  have he (z : E) : g (r • z) = f z := congr_arg f (inv_smul_smul₀ hr z)
  calc
    _ = (Measure.map (fun z => r • z) volume).withDensity g := by
      ext s hs
      rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
        setLIntegral_map hs hg hm]
      simp only [he]
    _ = _ := by
      rw [Measure.map_addHaar_smul volume hr, withDensity_smul_measure,
        ← withDensity_smul _ hg, abs_inv, abs_pow]
      rfl

theorem map_smul_Λ {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun z => r • z) (Λ E) = ENNReal.ofReal |r| • Λ E := by
  have hr' : 0 < |r| := abs_pos.mpr hr
  rw [Λ_eq_withDensity, map_smul_withDensity measurable_ΛDensity hr,
    ← withDensity_smul _ measurable_ΛDensity]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  unfold ΛDensity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr'.le, norm_smul,
    Real.norm_eq_abs, abs_inv, mul_pow, inv_pow]
  congr 1
  rw [← div_div, div_inv_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
  rw [pow_succ]
  field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

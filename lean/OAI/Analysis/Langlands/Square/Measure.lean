module

public import OAI.Analysis.Langlands.Square.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Square angular measure and momentum coordinates. The angular probability
`ω` has density `density θ / area` against counting × Lebesgue on
`arc`.

We use negative log radius for `Xi`; `rays` is angular probability ×
Lebesgue. The bottom convention at boundaries is irrelevant.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands.Square

open MeasureTheory Set Filter
open scoped ENNReal

def density (t : ℝ) : ℝ :=
  1 / (Real.pi * (1 + t^2)^2)

/-- Unnormalized angular measure on one face. -/
def edge : Measure ℝ :=
  (volume.restrict (Icc (-1) 1)).withDensity (fun t ↦ ENNReal.ofReal (density t))

/-- Unnormalized angular measure. -/
def angles : Measure Angle := Measure.count.prod edge

/-- Normalization: the square Gaussian second moment. -/
def area : ℝ := (angles univ).toReal

/-- Angular probability. -/
def ω : Measure Angle :=
  (angles univ)⁻¹ • angles

lemma density_pos (t : ℝ) : 0 < density t := by unfold density; positivity

lemma density_le (t : ℝ) : density t ≤ 1 := by
  unfold density
  rw [div_le_one (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_pi_div_two])
    (one_le_pow₀ (by linarith [sq_nonneg t]))

@[fun_prop] lemma continuous_density : Continuous density := by
  unfold density
  fun_prop (disch := intro; positivity)

instance : IsFiniteMeasure edge where
  measure_univ_lt_top := by
    rw [edge, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      _ ≤ ∫⁻ _ : ℝ in Icc (-1) 1, ENNReal.ofReal 1 :=
        lintegral_mono (fun t ↦ ENNReal.ofReal_le_ofReal (density_le t))
      _ < ⊤ := by simp

lemma edge_mass_pos : 0 < edge univ := by
  rw [edge, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_pos_iff_support continuous_density.measurable.ennreal_ofReal]
  have hs : Function.support (fun t ↦ ENNReal.ofReal (density t)) = univ :=
    eq_univ_of_forall (fun t ↦ (ENNReal.ofReal_pos.mpr (density_pos _)).ne')
  rw [hs, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

instance : IsFiniteMeasure angles := by unfold angles; infer_instance

lemma angles_mass_pos : 0 < angles univ := by
  rw [angles, ← univ_prod_univ, Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by simp) edge_mass_pos.ne')

lemma area_pos : 0 < area :=
  ENNReal.toReal_pos angles_mass_pos.ne' (measure_ne_top _ _)

lemma ofReal_area : ENNReal.ofReal area = angles univ :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

instance : IsProbabilityMeasure ω where
  measure_univ := by
    rw [ω, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel angles_mass_pos.ne' (measure_ne_top _ _)

lemma area_smul_omega : ENNReal.ofReal area • ω = angles := by
  rw [ofReal_area, ω, ← mul_smul, ENNReal.mul_inv_cancel angles_mass_pos.ne' (measure_ne_top _ _),
    one_smul]

lemma ae_edge : ∀ᵐ t ∂edge, t ∈ Ioo (-1) 1 := by
  apply (withDensity_absolutelyContinuous ..).ae_le
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma ae_arcOpen : ∀ᵐ a ∂ω, a ∈ arcOpen := by
  unfold ω
  apply Measure.ae_smul_measure
  exact (Measure.quasiMeasurePreserving_snd (μ := Measure.count) (ν := edge)).ae ae_edge
    |>.mono (fun _ h ↦ ⟨trivial, h⟩)

lemma ae_arc : ∀ᵐ a ∂ω, a ∈ arc := ae_arcOpen.mono (fun _ h ↦ arcOpen_subset_arc h)

abbrev Xi := Angle × ℝ

def radius (p : Xi) : ℝ := Real.exp (-p.2)
def coord (p : Xi) : ℂ := radius p • dir p.1
def rays : Measure Xi := ω.prod volume

lemma radius_pos (p : Xi) : 0 < radius p := Real.exp_pos _

@[fun_prop] lemma continuous_radius : Continuous radius := continuous_snd.neg.rexp
@[fun_prop] lemma continuous_coord : Continuous coord :=
  continuous_radius.smul (continuous_dir.comp continuous_fst)

instance : SigmaFinite rays := by unfold rays; infer_instance

lemma ae_rays : ∀ᵐ p ∂rays, p.1 ∈ arcOpen :=
  (Measure.quasiMeasurePreserving_fst ..).ae ae_arcOpen

lemma D_coord {p : Xi} (hp : p.1 ∈ arc) : D (coord p) = radius p :=
  D_ray hp (radius_pos p).le

lemma D_coord_ae : ∀ᵐ p ∂rays, D (coord p) = radius p :=
  ae_rays.mono (fun _ h ↦ D_coord (arcOpen_subset_arc h))

end OAI.Analysis.Langlands.Square

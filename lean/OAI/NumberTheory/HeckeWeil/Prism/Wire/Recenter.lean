module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Radial
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open OAI.NumberTheory.Transcendence.Tensor Real MeasureTheory

variable {R : Type}
variable (v : Studio R)

/-- Volume in focus coordinates, restricted to positive halfspace. -/
def coneVolume : Measure Coord :=
  (volume.restrict (Set.Ioi 0)).prod volume

@[fun_prop] lemma measurable_focus : Measurable v.focus := by unfold focus; fun_prop

@[fun_prop] lemma measurable_conePDF [KernelAPI] : Measurable v.conePDF := by
  unfold conePDF; fun_prop

@[fun_prop] lemma measurable_idealPDF : Measurable idealPDF := by unfold idealPDF U; fun_prop

lemma coneVolume_eq :
    coneVolume = volume.restrict ((Set.Ioi 0) ×ˢ Set.univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

variable [Finite R] [Nonempty R]

variable [KernelAPI]

lemma volume_eq :
    volume = ENNReal.ofReal v.δ • Measure.map v.focus volume := by
  let f := (-v.δ - ·)
  let g := (√v.δ • · : Plane → Plane)
  have hf : Measure.map f volume = volume := Measure.map_sub_left_eq_self _ _
  have hg : Measure.map g volume = ENNReal.ofReal v.δ⁻¹ • volume := by
    rw [Measure.map_addHaar_smul _ (sqrt_pos.mpr v.δ_pos).ne']
    simp [Plane, sq_sqrt v.δ_pos.le, abs_of_pos v.δ_pos]
  rw [KernelAPI.volume_site]
  change _ = _ • Measure.map (WithLp.toLp 2 ∘ Prod.map f g) (volume.prod volume)
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hf]
  conv_rhs => rw [← Measure.prod_swap]
  rw [hg, Measure.prod_smul_left, Measure.map_smul, Measure.prod_swap, Measure.map_smul,
    smul_smul, ← ENNReal.ofReal_mul v.δ_pos.le, mul_inv_cancel₀ v.δ_pos.ne',
    ENNReal.ofReal_one, one_smul] <;> exact (show Measurable _ by fun_prop).aemeasurable

lemma cone_eq :
    volume.restrict v.cut = ENNReal.ofReal v.δ • Measure.map v.focus coneVolume := by
  have e : v.focus ⁻¹' v.cut = Set.Ioi 0 ×ˢ Set.univ := by
    ext p; simp [cut, v.focal_apply, focus]
  rw [v.volume_eq, Measure.restrict_smul, Measure.restrict_map v.measurable_focus
    v.measurableSet_cut, e, coneVolume_eq]

lemma recenter (x y) :
    v.readout x y = ∫ p, v.conePDF p * v.fieldTest x y (v.focus p) ∂coneVolume := by
  rw [readout, bose, restrict_withDensity v.measurableSet_cut,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    v.cone_eq, integral_smul_measure,
    integral_map v.measurable_focus.aemeasurable ?_,
    ENNReal.toReal_ofReal v.δ_pos.le, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun p => ?_)
    have : 0 ≤ betaSite 0 (v.focus p) := KernelAPI.beta_nonneg _ _
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal this, conePDF]
    ring
  · apply Measurable.aestronglyMeasurable
    fun_prop

section

omit [KernelAPI]

/-- Decay envelope. -/
def cover (p : Coord) := (1 + ‖p‖) ^ (-(4 : ℝ))

lemma cover_integrable : Integrable cover coneVolume := by
  rw [coneVolume_eq, Measure.volume_eq_prod]
  exact (integrable_one_add_norm (by simp [Coord, Plane, Module.finrank_prod]; norm_num)).restrict

/-- Integrated error constant. -/
def readingC := radialC * ∫ p, cover p ∂coneVolume

lemma readingC_nonneg : 0 ≤ readingC :=
  mul_nonneg radialC_nonneg (integral_nonneg fun p => by unfold cover; positivity)

lemma radial_mul {p : Coord} (hp : 0 ≤ p.1) {x c} (hc : 0 ≤ c)
    (h : |x| ≤ c * v.δ * (1 + ‖p‖)) :
    |(v.conePDF p - idealPDF p) * x| ≤ c * radialC * cover p := by
  rw [abs_mul, cover, rpow_neg (by positivity), rpow_ofNat,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |v.conePDF p - idealPDF p| * (c * v.δ * (1 + ‖p‖)) * (1 + ‖p‖) ^ 4 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (v.radial hp) hc]

end

lemma reading {F : Coord → ℝ} (hF : Measurable F)
    (hI : Integrable (fun p => idealPDF p * F p) coneVolume) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p, |F p| ≤ c * v.δ * (1 + ‖p‖)) :
    (∫ p, v.conePDF p * F p ∂coneVolume) ≤
      (∫ p, idealPDF p * F p ∂coneVolume) + c * readingC := by
  let e p := (v.conePDF p - idealPDF p) * F p
  have u := cover_integrable.const_mul (c * radialC)
  have t : ∀ᵐ p ∂coneVolume, ‖e p‖ ≤ c * radialC * cover p := by
    rw [coneVolume_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact v.radial_mul (le_of_lt hp.1) hc (h _)
  have i : Integrable e coneVolume :=
    u.mono' (Measurable.aestronglyMeasurable (by unfold e; fun_prop)) t
  have z : ∀ p, v.conePDF p * F p = idealPDF p * F p + e p := by intro; unfold e; ring
  simp_rw [z]
  rw [readingC, integral_add hI i, add_le_add_iff_left, ← mul_assoc, ← integral_const_mul]
  exact integral_mono_ae i u (t.mono fun _ k => (le_abs_self _).trans k)

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

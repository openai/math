module

public import OAI.NumberTheory.Langlands.Direction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SlopeMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integrating in axial coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Real (sqrt exp log)

/-- Identify an extended charge with a real. -/
structure Clears (x : ℝ≥0∞) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  eq : x = ENNReal.ofReal r

namespace Clears
variable {x y : ℝ≥0∞} {r t : ℝ}

lemma ofReal (hr : 0 ≤ r) : Clears (ENNReal.ofReal r) r := ⟨hr,rfl⟩

lemma toReal (h : Clears x r) : x.toReal = r := h.eq ▸ ENNReal.toReal_ofReal h.nonneg

lemma ne (h : Clears x r) : x ≠ ⊤ := h.eq ▸ ENNReal.ofReal_ne_top

lemma add (h : Clears x r) (k : Clears y t) : Clears (x+y) (r+t) :=
  ⟨add_nonneg h.nonneg k.nonneg,
    by rw [h.eq,k.eq,ENNReal.ofReal_add h.nonneg k.nonneg]⟩

lemma mul (h : Clears x r) (k : Clears y t) : Clears (x*y) (r*t) :=
  ⟨mul_nonneg h.nonneg k.nonneg, by rw [h.eq,k.eq,ENNReal.ofReal_mul h.nonneg]⟩

lemma mono (h : Clears x r) (k : Clears y t) (hle : x ≤ y) : r ≤ t :=
  (ENNReal.ofReal_le_ofReal_iff k.nonneg).mp (by rwa [← h.eq,← k.eq])

lemma unique (h : Clears x r) (k : Clears x t) : r = t := h.toReal.symm.trans k.toReal

lemma of_ne (h : x ≠ ⊤) : Clears x x.toReal := ⟨ENNReal.toReal_nonneg,
  (ENNReal.ofReal_toReal h).symm⟩

lemma cancel (h : Clears (x+y) r) (k : Clears y t) : Clears x (r-t) := by
  have hx := of_ne (ne_top_of_le_ne_top h.ne (show x ≤ x+y by simp))
  simpa [h.unique (hx.add k)] using hx

end Clears

namespace Pole

/-- Disintegration on slope and axial frequency. -/
lemma map_Λ (s : Pole) :
    Measure.map (fun p => p.2 • s.slice p.1) (slopeMeasure.prod (Λ ℝ)) = Λ Plane := by
  let φ : ℝ × ℝ → Plane := fun (x,y) => ⟨x,s.sign*y⟩
  have aux : (fun p : ℝ × ℝ => p.2 • s.slice p.1) =
      (fun p => φ (p.1*p.2,p.2)) := by
    funext p; apply Complex.ext <;> simp [φ,mul_comm]
  rw [aux]
  refine map_slopeMeasure_prod_Λ_of_volumePreserving ?_ ?_
  · have hk : MeasurePreserving (fun y : ℝ => s.sign * y) := by
      cases s
      · simp; exact MeasurePreserving.id _
      · simp; exact Measure.measurePreserving_neg _
    have hp : MeasurePreserving (Prod.map (@id ℝ) (fun y : ℝ => s.sign * y)) := by
      rw [Measure.volume_eq_prod]; exact (MeasurePreserving.id _).prod hk
    exact (Complex.volume_preserving_equiv_real_prod.symm _).comp hp
  · intro x v
    simp [φ, Complex.norm_def, Complex.normSq_apply, ← sq, mul_pow]

variable (s : Pole)

lemma lintegral_wedge {S} (hS : MeasurableSet S)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in s.wedge S, f z ∂Λ Plane) =
      ∫⁻ x in S, ∫⁻ t in Ioi (0:ℝ), f (t • s.slice x) ∂Λ ℝ ∂slopeMeasure := by
  let g (p : ℝ × ℝ) := p.2 • s.slice p.1
  have h : g ⁻¹' s.wedge S = S ×ˢ Ioi 0 := by
    ext p
    rw [mem_preimage]
    unfold g
    rw [ray_mem_wedge]
    exact and_comm
  have hg : Measurable g := by unfold g; fun_prop
  rw [← s.map_Λ, setLIntegral_map (s.measurable_wedge hS) hf hg, h,
    ← Measure.prod_restrict]
  exact lintegral_prod _ ((hf.comp hg).aemeasurable)

/-- Axial marginal on a wedge. -/
lemma lintegral_wedge_axial {S} (hS : MeasurableSet S)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in s.wedge S, f (s.v z) ∂Λ Plane) =
      slopeMeasure S * ∫⁻ t in Ioi (0:ℝ), f t ∂Λ ℝ := by
  rw [s.lintegral_wedge hS (by fun_prop)]
  simp only [v_smul, v_slice, mul_one, setLIntegral_const]
  rw [mul_comm]

end Pole

lemma clears_univ : Clears (slopeMeasure univ) 1 := by
  simpa using Clears.ofReal (show 0 ≤ (1:ℝ) by norm_num)

lemma Cone.clears (C : Cone) : Clears (slopeMeasure (Ioo C.l C.h)) C.arch :=
  ⟨C.arch_pos.le, by rw [measure_congr Ioo_ae_eq_Ioc,slopeMeasure_Ioc C.lt.le]; rfl⟩

lemma mass_axialBand {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Clears (Λ ℝ (Ioo a b)) (1/a-1/b) := by
  have hb := ha.trans_le hab
  have he : Λ ℝ (Ioo a b) + Λ ℝ (Ioi b) = Λ ℝ (Ioi a) := by
    rw [measure_congr Ioo_ae_eq_Ioc, ← measure_union (by exact Ioc_disjoint_Ioi_same)
      measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hab]
  refine Clears.cancel (y := Λ ℝ (Ioi b)) ?_ ⟨by positivity, Λ_Ioi hb⟩
  rw [he, Λ_Ioi ha]
  exact Clears.ofReal (by positivity)

lemma cost_axialBand {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Clears (∫⁻ t in Ioo a b, ENNReal.ofReal t ∂Λ ℝ) (log (b/a)) := by
  have hb := ha.trans_le hab
  refine ⟨Real.log_nonneg ((one_le_div ha).mpr hab), ?_⟩
  rw [Λ_real, restrict_withDensity measurableSet_Ioo,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h : (∫ t in Ioo a b, 1/t) = log (b/a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      integral_one_div_of_pos ha hb]

  have hi : IntegrableOn (fun t : ℝ => 1/t) (Ioo a b) :=
    (ContinuousOn.integrableOn_Icc
      (continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne'))).mono_set
      Ioo_subset_Icc_self
  have ht : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => ha.trans h.1
  rw [← h,ofReal_integral_eq_lintegral_ofReal hi (ht.mono fun _ h => by dsimp; positivity)]
  refine lintegral_congr_ae (ht.mono fun t ht => ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma cost_shiftBand {a b d g : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hga : g ≤ d*a) :
    Clears (∫⁻ t in Ioo a b, ENNReal.ofReal (d*t-g) ∂Λ ℝ) (d * log (b/a) - g*(1/a-1/b)) := by
  apply Clears.cancel _ ((Clears.ofReal hg).mul (mass_axialBand ha hab))
  rw [← setLIntegral_const, ← lintegral_add_left (by fun_prop)]
  convert! (Clears.ofReal hd).mul (cost_axialBand ha hab) using 1
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add _ hg, sub_add_cancel]
  linarith [mul_le_mul_of_nonneg_left ht.1.le hd]

namespace Pole

variable (s : Pole)

/-- Integrating where an axis condition holds on a wedge. -/
lemma lintegral_axial {S D : Set ℝ} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hD' : D ⊆ Ioi 0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in s.wedge S ∩ s.v ⁻¹' D, f (s.v z) ∂Λ Plane) =
      slopeMeasure S * ∫⁻ t in D, f t ∂Λ ℝ := by
  have he := s.lintegral_wedge_axial hS (hf.indicator hD)
  simp only [← indicator_comp_right] at he

  rw [lintegral_indicator (hD.preimage s.continuous_v.measurable), lintegral_indicator hD,
    Measure.restrict_restrict (hD.preimage s.continuous_v.measurable),
    Measure.restrict_restrict hD, inter_eq_self_of_subset_left hD', inter_comm] at he
  exact he

lemma measure_axial {S D : Set ℝ} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hD' : D ⊆ Ioi 0) :
    Λ Plane (s.wedge S ∩ s.v ⁻¹' D) = slopeMeasure S * Λ ℝ D := by
  simpa using s.lintegral_axial hS hD hD' (f := fun _ => 1) measurable_const

/-- First angular moment in wedge. -/
def moment (S : Set ℝ) (f : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in S, f (s.slice x) ∂slopeMeasure

@[simp] lemma moment_v (S) :
    s.moment S (fun z => ENNReal.ofReal (s.v z)) = slopeMeasure S := by
  simp [moment]

lemma lintegral_wedge_shell {S} (hS : MeasurableSet S)
    {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hf' : ∀ x ∈ S, ∀ t : ℝ, 0 < t → f (t • s.slice x) = ENNReal.ofReal t * f (s.slice x))
    {g : Plane → ℝ} (hg : Measurable g)
    (hg' : ∀ x ∈ S, ∀ t : ℝ, 0 < t → g (t • s.slice x) = t * g (s.slice x))
    (hg₀ : ∀ x ∈ S, 0 < g (s.slice x))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ z in s.wedge S ∩ g ⁻¹' Ioo a b, f z ∂Λ Plane) =
      ENNReal.ofReal (log (b/a)) * s.moment S f := by
  rw [inter_comm, ← Measure.restrict_restrict (hg measurableSet_Ioo),
    ← lintegral_indicator (hg measurableSet_Ioo),
    s.lintegral_wedge hS (hf.indicator (hg measurableSet_Ioo)), moment,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun hS fun x hx => ?_
  let y := g (s.slice x)
  have hy : 0 < y := hg₀ x hx
  have hi : 0 < a/y := by positivity
  have hi' : a/y ≤ b/y := by gcongr
  rw [show b/a = (b/y)/(a/y) by field_simp,
      ← (cost_axialBand hi hi').eq,
      ← lintegral_mul_const _ (by fun_prop)]

  have hs : Ioo (a/y) (b/y) ⊆ Ioi 0 := fun _ ht => hi.trans ht.1
  rw [← inter_eq_self_of_subset_left hs,
    ← Measure.restrict_restrict measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have he : t • s.slice x ∈ g ⁻¹' Ioo a b ↔ t ∈ Ioo (a/y) (b/y) := by
    rw [mem_preimage,hg' x hx t ht,mem_Ioo,mem_Ioo,div_lt_iff₀ hy,lt_div_iff₀ hy]
  by_cases h : t ∈ Ioo (a/y) (b/y)
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h,hf' x hx t ht]
  · rw [indicator_of_notMem (he.not.mpr h),indicator_of_notMem h]

end Pole

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

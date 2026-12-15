module
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Profile.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Band
open Profile MeasureTheory

variable (I : Band)

lemma isBand : IsBand I := isBand_Ico I.pos _

lemma measurableSet : MeasurableSet (I : Set ℝ) := I.isBand.measurable

lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top

lemma logHaar_real : logHaar.real I = I.len :=
  (logHaar_real_Ico I.pos I.lt.le).trans I.len_eq.symm

lemma integrable_inv :
    IntegrableOn (fun r => r⁻¹) I logHaar :=
  (logHaar_integrableOn_Ici_inv I.pos).mono_set Set.Ico_subset_Ici_self

lemma integral_inv :
    ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, logHaar_integral_Icc_inv I.pos I.lt.le,
    width, one_div, one_div]

/-- Rectangular profile. -/
def up (a t : ℝ) : ℝ → ℝ := rise a t I

open Classical in
/-- Profile with top height `t + c/r` on the band. -/
def lid (a t c : ℝ) (r : ℝ) : ℝ :=
  if r ∈ I then max a (t + c / r) else a

variable (a t c : ℝ) {r : ℝ}

lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t :=
  rise_of_mem a t h

lemma up_of_notMem (h : r ∉ I) : I.up a t r = a :=
  rise_of_notMem a t h

lemma window_up : Window a (I.up a t) :=
  I.isBand.window_rise ..

lemma integral_up :
    ∫ r, I.up a t r - a ∂logHaar = I.len * (max a t - a) := by
  rw [up, integral_rise I.measurableSet, logHaar_real]

lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a (t + c / r) :=
  ite_eq_left h

lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a :=
  ite_eq_right h

lemma lid_le (r : ℝ) :
    I.lid a t c r ≤ max a (t + |c| / I.lo) := by
  by_cases h : r ∈ I
  · rw [I.lid_of_mem _ _ _ h]
    exact max_le_max_left _ (by gcongr; exact I.pos; exact le_abs_self c; exact h.1)
  · rw [I.lid_of_notMem _ _ _ h]
    exact le_max_left ..

lemma window_lid : Window a (I.lid a t c) := by
  classical
  refine I.isBand.window ?_ (fun _ _ h => I.lid_of_notMem _ _ _ h) ?_ _
    (fun r _ => I.lid_le _ _ _ _)
  · exact Measurable.ite I.measurableSet
      (measurable_const.max (measurable_const.add (measurable_const.div measurable_id')))
      measurable_const
  · intro r hr
    rw [I.lid_of_mem _ _ _ hr]
    exact le_max_left ..

lemma lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  by_cases h : r ∈ I
  · rw [lid_of_mem _ _ _ _ h, up_of_mem _ _ _ h, zero_div, add_zero]
  · rw [lid_of_notMem _ _ _ _ h, up_of_notMem _ _ _ h]

lemma integral_lid (ht : ∀ r ∈ I, a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * (t - a) + c * I.width := by
  have e : (fun r => I.lid a t c r - a) =
      (I : Set ℝ).indicator (fun r => t - a + c * r⁻¹) := by
    funext r
    by_cases h : r ∈ I
    · rw [lid_of_mem _ _ _ _ h, max_eq_right (ht r h),
        Set.indicator_of_mem (show r ∈ (I : Set ℝ) from h), div_eq_mul_inv, add_sub_right_comm]
    · rw [lid_of_notMem _ _ _ _ h, sub_self,
        Set.indicator_of_notMem (show r ∉ (I : Set ℝ) from h)]
  rw [e, integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  · exact integrableOn_const I.logHaar_lt_top.ne
  · exact I.integrable_inv.const_mul _

end OAI.NumberTheory.Beal.Band

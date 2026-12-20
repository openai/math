module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.Prob.Energy.Defs

import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.Prob.Law.Square
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy of a resolution

By area, the (flag) energy is half the uncentered second moment of
the resolving score. Also one-sided estimates without global second
moment. No closedness.
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.Degree.Resolved
open HeckeWeil.AR MeasureTheory Set

variable {L : Type*} [RankLat L] {Ω : Type*} [MeasurableSpace Ω]
    {D : Degree L} {x : Label L Ω} {f : Ω → ℝ}
    (h : D.Resolved x f)
include h

private lemma call_eq : D.call = (Law.of x.mass f h.integrable).call := by
  ext t
  rw [Law.call_of, h.call]

private lemma put_eq : D.put = (Law.of x.mass f h.integrable).put := by
  ext t
  rw [Law.put_of, h.put]

lemma finite_iff_integrable : D.Finite ↔ Integrable (fun z => f z ^ 2) x.mass := by
  rw [finite_iff_area, h.call_eq, h.put_eq, ← Law.sq_area, Law.sq_of]

/-- Finite energy iff score square-integrable. -/
lemma finite_iff : D.Finite ↔ MemLp f 2 x.mass := by
  rw [memLp_two_iff_integrable_sq h.integrable.aestronglyMeasurable,
    h.finite_iff_integrable]

/-- If energy finite, computes it by the score law.
Otherwise both sides here are the default zero by convention. -/
lemma energy_eq : D.energy = (∫ z, f z ^ 2 ∂x.mass) / 2 := by
  by_cases hD : D.Finite
  · rw [hD.energy_area, h.call_eq, h.put_eq, ← Law.second_of _ f h.integrable,
      Law.second_area]
    ring
  · rw [integral_undef (h.finite_iff_integrable.not.mp hD), zero_div]
    apply Real.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    exact hD ⟨b, fun _ hp => hb (mem_image_of_mem _ hp)⟩

omit h in
private lemma one_sided (F : ℝ → ℝ) (hF : Continuous F) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (he : ∀ t, F t = ∫ z, max (f z - t) 0 ∂μ)
    (hs : MemLp (fun z => max (f z) 0) 2 μ) (K : ℝ) :
    (∫ t in Ioc 0 K, F t) ≤ (∫ z, (max (f z) 0)^2 ∂μ) / 2 := by
  let m := Law.of μ _ (hs.integrable (by norm_num))
  have hi := Law.sq_area.mp (show m.Sq from (Law.sq_of ..).mpr hs.integrable_sq)
  rw [← Law.second_of μ _ (hs.integrable (by norm_num)), Law.second_area,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine le_trans ?_ (setIntegral_mono_set hi
    (.of_forall fun t => add_nonneg (m.call_nonneg t) (m.put_nonneg (-t)))
    (show Ioc 0 K ≤ᵐ[volume] Ioi (0:ℝ) from .of_forall fun _ ht => ht.1))
  apply setIntegral_mono_on
    (hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hi.mono_set fun _ ht => ht.1) measurableSet_Ioc
  intro t ht
  have h0 : F t = m.call t := by
    rw [he, Law.call_of]
    simp_rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr ht.1.le)]
  rw [h0]
  exact le_add_of_nonneg_right (m.put_nonneg _)

lemma call_area_le (hs : MemLp (fun z => max (f z) 0) 2 x.mass) (K : ℝ) :
    (∫ t in Ioc 0 K, D.call t) ≤ (∫ z, (max (f z) 0)^2 ∂x.mass) / 2 :=
  one_sided D.call D.continuous_call h.call hs K

lemma put_area_le (hs : MemLp (fun z => max (-f z) 0) 2 x.mass) (K : ℝ) :
    (∫ t in Ioc 0 K, D.put (-t)) ≤ (∫ z, (max (-f z) 0)^2 ∂x.mass) / 2 := by
  apply one_sided (fun t => D.put (-t)) (D.continuous_put.comp continuous_neg)
    (f := fun z => -f z) _ hs K
  intro t
  simp only [h.put, sub_eq_add_neg, add_comm (-t)]

end OAI.NumberTheory.BSD.Degree.Resolved

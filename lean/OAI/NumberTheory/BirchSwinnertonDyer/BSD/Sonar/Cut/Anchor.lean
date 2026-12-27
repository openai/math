module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Plumb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Dip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Spindrift
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# General sharp spectral proposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

variable {ι : Type} {u c : ι → ℝ} {m : ℂ → ℝ} {d : ℝ}

open Set
local notation "γ" => Real.eulerMascheroniConstant

def drift (u c : ι → ℝ) (r C y : ℝ) := front u c y - (r * log y + (r * γ + C))
def centered (u c : ι → ℝ) (r C y : ℝ) := y * drift u c r C y

structure Crossing (h : Chord u c m d) (C : ℝ) : Prop where
  an : AnalyticOnNhd ℂ (dive (front u c)) {z | 0 < z.re}
  sum (z : ℂ) (hz : 0 < z.re)
      (hs : Summable (fun i => c i * Complex.exp (-z*u i))) :
    HasSum (fun i => c i * Complex.exp (-z*u i)) (dive (front u c) z)
  limit : Tendsto (fun x => drop (front u c) x + m 0 * log x) (𝓝[>] 0) (𝓝 C)
  precise : ∃ b : ℝ, Banker h.shoal (wake u c (m 0) b) ∧
    (fun y => centered u c (m 0) C y - wake u c (m 0) b y) =O[atTop] fun y => y⁻¹
  lees : Lees m d (centered u c (m 0) C)

private lemma light_of_tiles {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ioc 0 1))
    {C : ℝ} (hc : ∀ Y : ℝ, 1 ≤ Y → Pays (tile Y) 1 (fun y => y * f y) C) : Light f := by
  refine ⟨hf,?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  have me : Measurable (fun y => f y / (1+y)) := by fun_prop
  apply IntegrableOn.union
  · refine hi.integrable.mono me.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have := hy.1
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1+y)]
    exact div_le_self (norm_nonneg _) (by linarith)
  · refine (sink (by fun_prop) hc).integrable.mono me.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h : 0 < y := zero_lt_one.trans hy
    rw [show y*f y*(y^2)⁻¹ = f y / y by field_simp,
      norm_div, norm_div, Real.norm_of_nonneg h.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1+y)]
    gcongr
    linarith

theorem Chord.crossing (h : Chord u c m d) : ∃ C : ℝ, Crossing h C := by
  obtain ⟨b,B,K,w,s⟩ := h.asymptotic
  let C := B - m 0 * γ
  let R := centered u c (m 0) C
  let F := wake u c (m 0) b
  have d0 : Measurable (drift u c (m 0) C) :=
    (h.measurable_front c).sub (by fun_prop)
  have rm : Measurable R := measurable_id.mul d0
  have fm : Measurable F := w.meas
  rw [show B = m 0 * γ + C by unfold C; ring] at s
  change ∀ y, 1 ≤ y → ‖R y - F y‖ ≤ _ at s
  have near : (fun y => R y - F y) =O[atTop] fun y => y⁻¹ := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    have := zero_lt_one.trans_le hy
    simpa [Real.norm_of_nonneg (show 0 ≤ y⁻¹ by positivity), abs_of_pos this] using s y hy
  have near0 y (hy : 1 ≤ y) : ‖R y - F y‖ ≤ |K| := by
    refine (s y hy).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (zero_lt_one.trans_le hy)]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy)
  have L : Light (drift u c (m 0) C) := by
    obtain ⟨M,_,bulk⟩ := w.render.bulk
    refine light_of_tiles d0 ?_ (C := |K| + M*((max 1 2 : ℕ) : ℝ)^(d+1)) (fun Y hY => ?_)
    · exact ((h.int_front c zero_le_one).sub
        ((intervalIntegral.intervalIntegrable_log'.const_mul _).add intervalIntegrable_const)).1
    · have p : Pays (tile Y) 1 (fun y => R y - F y) |K| :=
        pays_bound one_ne_zero (rm.sub fm).aestronglyMeasurable
          ((tile_mem Y).mono (fun y hy => near0 y (hY.trans hy.1.le)))
      simpa only [F, sub_add_cancel] using! p.add (bulk 1 one_ne_zero Y hY)
  have d1 x (hx : 0 < x) : Dip (front u c) x
      (drop (drift u c (m 0) C) x + C - m 0 * log x) := by
    have j : Dip (drift u c (m 0) C) x (drop (drift u c (m 0) C) x) := ⟨L.pay_exp hx,rfl⟩
    convert! j.add (((Dip.logarithm hx).mul (m 0)).add (Dip.const hx (m 0 * γ + C))) using 1
    · funext; simp [drift]
    · ring
  refine ⟨C, ?_, fun z hz hs => (h.dive_front hz hs).2, ?_, ⟨b,w,near⟩, ?_⟩
  · exact analyticOnNhd_id.mul (analytic_castDrop (h.measurable_front c) (fun hx => (d1 _ hx).int))
  · have t := L.tendsto.add_const C
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(d1 x hx).val]; ring
  · refine w.lees.perturb rm ?_ (near.trans_tendsto tendsto_inv_atTop_zero)
    intro a
    obtain ⟨D,f⟩ := w.bdd a
    exact ⟨_,fun y hy => (norm_le_norm_sub_add (R y) (F y)).trans
      (add_le_add (near0 y hy.1) (f _ ⟨zero_le_one.trans hy.1,hy.2⟩))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

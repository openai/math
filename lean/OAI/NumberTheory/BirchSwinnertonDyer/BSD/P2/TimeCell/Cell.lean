module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Variation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Indicator profiles of time cells. The variants agree in volume integrals,
but the choice of endpoints can matter for signs of inequalities and tests
at atoms. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
namespace TimeCell
variable (c : TimeCell)

/-- A choice of endpoint convention. -/
inductive Cut where
  | left | right | open | closed

def span : Cut → Set ℝ
  | .left => Ico c.a c.b
  | .right => Ioc c.a c.b
  | .open => Ioo c.a c.b
  | .closed => Icc c.a c.b

def window (e : Cut) := c.band (c.span e)
variable (e : Cut)

lemma Ioo_subset_span : Ioo c.a c.b ⊆ c.span e := by
  cases e
  · exact Ioo_subset_Ico_self
  · exact Ioo_subset_Ioc_self
  · exact subset_rfl
  · exact Ioo_subset_Icc_self

lemma span_subset_Icc : c.span e ⊆ Icc c.a c.b := by
  cases e
  · exact Ico_subset_Icc_self
  · exact Ioc_subset_Icc_self
  · exact Ioo_subset_Icc_self
  · exact subset_rfl

lemma measurableSet_span : MeasurableSet (c.span e) := by
  cases e
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo
  · exact measurableSet_Icc

lemma interior_subset_window : interior c.set ⊆ c.window e := by
  rw [c.interior_set]
  exact fun _ hx => ⟨c.Ioo_subset_span e hx.1, hx.2⟩

lemma window_subset_closure : c.window e ⊆ closure c.set := by
  rw [c.closure_set]
  exact fun _ hx => ⟨c.span_subset_Icc e hx.1, hx.2⟩

lemma window_left : c.window .left = c.set := rfl
lemma window_open : c.window .open = interior c.set := c.interior_set.symm
lemma window_closed : c.window .closed = closure c.set := c.closure_set.symm

lemma window_ae_eq : c.window e =ᵐ[volume] c.set := by
  rw [_root_.Filter.eventuallyEqSet_iff]
  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp c.interior_ae_eq, _root_.Filter.eventuallyEqSet_iff.mp c.closure_ae_eq]
    with _ hi hc using ⟨fun h => hc.mp (c.window_subset_closure e h),
      fun h => c.interior_subset_window e (hi.mpr h)⟩

lemma prof_level :
    Function.FactorsThrough ((c.window e).indicator (1 : TimeAxis → ℝ)) c.F.resTime := by
  intro x y h
  have ht := congrArg TimeType.t h
  have hg := congrArg TimeType.g h
  simp only [Level.resTime_t, Level.resTime_g] at ht hg
  have iff : x ∈ c.window e ↔ y ∈ c.window e := by
    rw [window, mem_band, mem_band, ht, hg]
  by_cases hx : x ∈ c.window e
  · rw [indicator_of_mem hx, indicator_of_mem (iff.mp hx)]; rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt iff.mpr hx)]

lemma prof_compact :
    ∃ L, ∀ z, ((c.window e).indicator (1 : TimeAxis → ℝ)) z ≠ 0 → |z.t| ≤ L := by
  refine ⟨max |c.a| |c.b|, fun z hz => ?_⟩
  have hz' := c.span_subset_Icc e (mem_of_indicator_ne_zero hz).1
  exact abs_le_max_abs_abs hz'.1 hz'.2

def cutProfile : Profile where
  toFun := (c.window e).indicator 1
  level' := ⟨_,prof_level c e⟩
  meas g := by
    have hm : MeasurableSet (c.window e) := c.measurableSet_band (c.measurableSet_span e)
    exact (measurable_const.indicator hm).comp (by fun_prop)
  tail := Profile.Tail.of_compact (prof_compact c e) ⟨1, by
    intro z
    by_cases hz : z ∈ c.window e
    · rw [indicator_of_mem hz, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hz, abs_zero]
      exact zero_le_one⟩

lemma cutProfile_apply (z) : c.cutProfile e z = (c.window e).indicator 1 z := rfl

lemma cutProfile_nonneg : 0 ≤ c.cutProfile e :=
  indicator_nonneg (fun _ _ => zero_le_one)

lemma atLevel_cutProfile : (c.cutProfile e).AtLevel c.F := prof_level c e

lemma compact_cutProfile : (c.cutProfile e).Compact := prof_compact c e

lemma cutProfile_ae_eq : (c.cutProfile e) =ᵐ[volume] (c.cutProfile .left) := by
  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp (c.window_ae_eq e)] with z hz
  rw [cutProfile_apply, cutProfile_apply, window_left]
  by_cases hz' : z ∈ c.set
  · rw [indicator_of_mem hz', indicator_of_mem (hz.mpr hz')]
  · rw [indicator_of_notMem hz', indicator_of_notMem (mt hz.mp hz')]

lemma mu_cutProfile : (c.cutProfile e).mu = c.mass := by
  rw [Profile.mu, integral_congr_ae (c.cutProfile_ae_eq e)]
  exact (integral_indicator_one c.measurableSet_set).trans c.volumeReal_set

lemma nu_cutProfile :
    (c.cutProfile e).nu = (Real.exp c.b - Real.exp c.a) / c.F.degree := by
  rw [Profile.nu]
  have he : (fun z => z.R * c.cutProfile e z) =ᵐ[volume] c.set.indicator (fun z => z.R) := by
    filter_upwards [c.cutProfile_ae_eq e] with z hz
    rw [hz, cutProfile_apply, window_left]
    by_cases hz : z ∈ c.set
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  rw [integral_congr_ae he, integral_indicator c.measurableSet_set, set_eq_band]
  simp only [TimeType.R]
  rw [c.integral_band Real.continuous_exp.aestronglyMeasurable,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le c.lt.le, integral_exp,
    smul_eq_mul, div_eq_inv_mul]

lemma bv_cutProfile : (c.cutProfile e).BV := by
  intro g
  let f := fun t => Real.exp (t/2)
  by_cases hg : c.F.res g = c.g
  · have he : (fun t => (c.cutProfile e).bal ⟨t,g⟩) = (c.span e).indicator f := by
      ext t
      rw [Profile.bal, cutProfile_apply]
      by_cases ht : t ∈ c.span e
      · rw [indicator_of_mem ht, indicator_of_mem (show (⟨t,g⟩ : TimeAxis) ∈ c.window e from ⟨ht,hg⟩),
          Pi.one_apply, mul_one]
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : (⟨t,g⟩ : TimeAxis) ∈ c.window e => ht h.1), mul_zero]
    rw [he]
    have hm : Monotone f := by intro x y h; dsimp [f]; gcongr
    exact ((hm.monotoneOn _).variationBound (Real.exp_pos (c.b/2)).le
      (fun _ _ => (Real.exp_pos _).le) (fun _ ht => hm (c.span_subset_Icc e ht).2)).bv.indicator
      (by cases e <;> simp [span] <;> infer_instance)
  · have he : (fun t => (c.cutProfile e).bal ⟨t,g⟩) = fun _ => 0 := by
      ext t
      rw [Profile.bal, cutProfile_apply, indicator_of_notMem (fun h : (⟨t,g⟩ : TimeAxis) ∈ c.window e => hg h.2), mul_zero]
    rw [he]
    exact (VariationBound.const _ _).bv

lemma exp_mass_le_nu : Real.exp c.a * c.mass ≤ (c.cutProfile e).nu := by
  rw [nu_cutProfile, mass, dur, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := Real.add_one_le_exp (c.b - c.a)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

lemma nu_le_exp_mass : (c.cutProfile e).nu ≤ Real.exp c.b * c.mass := by
  rw [nu_cutProfile, mass, dur, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := Real.add_one_le_exp (c.a - c.b)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

lemma cutProfile_translate (u : TimeAxis) :
    (c.translate u).cutProfile e = (c.cutProfile e).right u := by
  ext z
  obtain ⟨z,rfl⟩ : ∃ x, z = x * u := ⟨z/u, (div_mul_cancel ..).symm⟩
  rw [Profile.right_apply, mul_inv_cancel_right, cutProfile_apply, cutProfile_apply]
  have he : z*u ∈ (c.translate u).window e ↔ z ∈ c.window e := by
    rw [window, window, mem_band, mem_band, TimeType.mul_t, TimeType.mul_g]
    refine and_congr ?_ ?_
    · cases e <;> simp [translate, span]
    · change c.F.res (z.g * u.g) = c.g * c.F.res u.g ↔ _
      rw [map_mul, mul_left_inj]
  by_cases hz : z ∈ c.window e
  · rw [indicator_of_mem hz, indicator_of_mem (he.mpr hz)]; rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt he.mp hz)]

def profile := c.cutProfile .left

lemma profile_apply (z) : c.profile z = c.set.indicator 1 z :=
  rfl

lemma profile_apply_of_mem {z : TimeAxis} (h : z ∈ c.set) :
    c.profile z = 1 := by rw [profile_apply, indicator_of_mem h]; rfl

lemma profile_apply_of_notMem {z : TimeAxis} (h : z ∉ c.set) :
    c.profile z = 0 := by rw [profile_apply, indicator_of_notMem h]

lemma profile_nonneg : 0 ≤ c.profile := c.cutProfile_nonneg _

lemma atLevel_profile : c.profile.AtLevel c.F := c.atLevel_cutProfile _

lemma compact_profile : c.profile.Compact := c.compact_cutProfile _

lemma bv_profile : c.profile.BV := c.bv_cutProfile _

lemma mu_profile : c.profile.mu = c.mass := c.mu_cutProfile _

lemma nu_profile : c.profile.nu = (Real.exp c.b - Real.exp c.a) / c.F.degree :=
  c.nu_cutProfile _


def openProfile := c.cutProfile .open

lemma openProfile_apply (z) : c.openProfile z = (interior c.set).indicator 1 z :=
  by rw [openProfile, cutProfile_apply, window_open]

lemma openProfile_apply_of_mem {z : TimeAxis} (h : z ∈ (interior c.set)) :
    c.openProfile z = 1 := by rw [openProfile_apply, indicator_of_mem h]; rfl

lemma openProfile_apply_of_notMem {z : TimeAxis} (h : z ∉ (interior c.set)) :
    c.openProfile z = 0 := by rw [openProfile_apply, indicator_of_notMem h]

lemma openProfile_nonneg : 0 ≤ c.openProfile := c.cutProfile_nonneg _

lemma atLevel_openProfile : c.openProfile.AtLevel c.F := c.atLevel_cutProfile _

lemma compact_openProfile : c.openProfile.Compact := c.compact_cutProfile _

lemma bv_openProfile : c.openProfile.BV := c.bv_cutProfile _

lemma mu_openProfile : c.openProfile.mu = c.mass := c.mu_cutProfile _

lemma nu_openProfile : c.openProfile.nu = (Real.exp c.b - Real.exp c.a) / c.F.degree :=
  c.nu_cutProfile _


def closedProfile := c.cutProfile .closed

lemma closedProfile_apply (z) : c.closedProfile z = (closure c.set).indicator 1 z :=
  by rw [closedProfile, cutProfile_apply, window_closed]

lemma closedProfile_apply_of_mem {z : TimeAxis} (h : z ∈ (closure c.set)) :
    c.closedProfile z = 1 := by rw [closedProfile_apply, indicator_of_mem h]; rfl

lemma closedProfile_apply_of_notMem {z : TimeAxis} (h : z ∉ (closure c.set)) :
    c.closedProfile z = 0 := by rw [closedProfile_apply, indicator_of_notMem h]

lemma closedProfile_nonneg : 0 ≤ c.closedProfile := c.cutProfile_nonneg _

lemma atLevel_closedProfile : c.closedProfile.AtLevel c.F := c.atLevel_cutProfile _

lemma compact_closedProfile : c.closedProfile.Compact := c.compact_cutProfile _

lemma bv_closedProfile : c.closedProfile.BV := c.bv_cutProfile _

lemma mu_closedProfile : c.closedProfile.mu = c.mass := c.mu_cutProfile _

lemma nu_closedProfile : c.closedProfile.nu = (Real.exp c.b - Real.exp c.a) / c.F.degree :=
  c.nu_cutProfile _


def iocProfile := c.cutProfile .right

lemma iocProfile_apply (z) : c.iocProfile z = (c.band (Ioc c.a c.b)).indicator 1 z :=
  rfl

lemma iocProfile_apply_of_mem {z : TimeAxis} (h : z ∈ (c.band (Ioc c.a c.b))) :
    c.iocProfile z = 1 := by rw [iocProfile_apply, indicator_of_mem h]; rfl

lemma iocProfile_apply_of_notMem {z : TimeAxis} (h : z ∉ (c.band (Ioc c.a c.b))) :
    c.iocProfile z = 0 := by rw [iocProfile_apply, indicator_of_notMem h]

lemma iocProfile_nonneg : 0 ≤ c.iocProfile := c.cutProfile_nonneg _

lemma atLevel_iocProfile : c.iocProfile.AtLevel c.F := c.atLevel_cutProfile _

lemma compact_iocProfile : c.iocProfile.Compact := c.compact_cutProfile _

lemma bv_iocProfile : c.iocProfile.BV := c.bv_cutProfile _

lemma mu_iocProfile : c.iocProfile.mu = c.mass := c.mu_cutProfile _

lemma nu_iocProfile : c.iocProfile.nu = (Real.exp c.b - Real.exp c.a) / c.F.degree :=
  c.nu_cutProfile _

lemma lowerSemicontinuous_openProfile : LowerSemicontinuous c.openProfile := by
  rw [show c.openProfile.toFun = _ from funext c.openProfile_apply]
  exact isOpen_interior.lowerSemicontinuous_indicator zero_le_one

lemma upperSemicontinuous_closedProfile : UpperSemicontinuous c.closedProfile := by
  rw [show c.closedProfile.toFun = _ from funext c.closedProfile_apply]
  exact isClosed_closure.upperSemicontinuous_indicator zero_le_one

lemma openProfile_le : c.openProfile ≤ c.cutProfile e := by
  intro z
  rw [openProfile_apply, cutProfile_apply]
  exact indicator_le_indicator_of_subset (c.interior_subset_window e) (fun _ => zero_le_one) _

lemma le_closedProfile : c.cutProfile e ≤ c.closedProfile := by
  intro z
  rw [closedProfile_apply, cutProfile_apply]
  exact indicator_le_indicator_of_subset (c.window_subset_closure e) (fun _ => zero_le_one) _

lemma profile_translate (u : TimeAxis) : (c.translate u).profile = c.profile.right u :=
  c.cutProfile_translate _ _

lemma Refines.profile_le {c d : TimeCell} (h : c.Refines d) : c.profile ≤ d.profile :=
  indicator_le_indicator_of_subset h.subset (fun _ => zero_le_one)

lemma sum_profile {t : Finset TimeCell} (hd : (t : Set TimeCell).PairwiseDisjoint TimeCell.set)
    (ht : (⋃ d ∈ t, d.set) = c.set) :
    ∑ d ∈ t, d.profile = c.profile := by
  ext z
  rw [Profile.sum_apply, c.profile_apply, ← ht, t.indicator_biUnion _ hd]
  rfl

def reflect : TimeCell :=
  ⟨c.F, c.g⁻¹, -c.b, -c.a, neg_lt_neg c.lt⟩

def Cut.reflect : Cut → Cut
  | .left => .right
  | .right => .left
  | .open => .open
  | .closed => .closed

@[simp] lemma reflect_dur : c.reflect.dur = c.dur := by simp [dur,reflect]; ring

@[simp] lemma reflect_mass : c.reflect.mass = c.mass := by
  rw [mass,reflect_dur]
  rfl

lemma reflect_window (z : TimeAxis) :
    z⁻¹ ∈ c.reflect.window e.reflect ↔ z ∈ c.window e := by
  rw [window, window, mem_band, mem_band, TimeType.inv_t, TimeType.inv_g]
  refine and_congr ?_ ?_
  · cases e <;> simp [reflect, Cut.reflect, span, and_comm]
  · change c.F.res z.g⁻¹ = c.g⁻¹ ↔ _
    rw [map_inv, inv_inj]

lemma reflect_cutProfile_transpose_apply (z : TimeAxis) :
    (c.reflect.cutProfile e.reflect).transpose z = z.R⁻¹ * c.cutProfile e z := by
  rw [Profile.transpose_apply, cutProfile_apply, cutProfile_apply]
  by_cases hz : z ∈ c.window e
  · rw [indicator_of_mem hz, indicator_of_mem ((c.reflect_window e z).mpr hz)]
    rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt (c.reflect_window e z).mp hz)]

lemma reflect_openProfile_transpose_apply (z : TimeAxis) :
    c.reflect.openProfile.transpose z = z.R⁻¹ * c.openProfile z :=
  c.reflect_cutProfile_transpose_apply .open z

end TimeCell
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Overlap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealRay

/-! Measures weighted by depth overlap. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory Filter
open scoped Ac ENNReal Topology

variable {R : Arith}

private lemma inner_of_le_finite {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [μ.InnerRegular] (h : ν ≤ μ) : ν.InnerRegular := by
  have : IsFiniteMeasure ν := ⟨(h _).trans_lt (measure_lt_top μ _)⟩
  constructor
  intro U hu r hr
  obtain ⟨K,k,c,a⟩ := hu.exists_isCompact_sdiff_lt (measure_ne_top μ U) (tsub_pos_of_lt hr).ne'
  refine ⟨K,k,c,?_⟩
  have b := (h _).trans_lt a
  rw [measure_sdiff k c.measurableSet.nullMeasurableSet (measure_ne_top ν K)] at b
  exact lt_of_not_ge fun bad => b.not_ge (tsub_le_tsub_left bad _)

variable (v w : R.Place)

def tintFn (e : v.Eval) := ENNReal.ofReal (v.lap w e)

def tintLaw := v.rawLaw.withDensity (v.tintFn w)

lemma continuous_tint : Continuous (v.tintFn w) := ENNReal.continuous_ofReal.comp (continuous_lap ..)

lemma tint_integral (g : v.Eval → ℝ) :
    (∫ e, g e ∂v.tintLaw w) = ∫ e, v.lap w e * g e ∂v.rawLaw := by
  rw [tintLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_tint ..).measurable (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [tintFn, ENNReal.toReal_ofReal (lap_nonneg ..), smul_eq_mul]

variable [SlopeTensor R]

lemma tintFn_le (e : v.Eval) : v.tintFn w e ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (v.lap_le_one w e)).trans_eq ENNReal.ofReal_one

lemma tint_le : v.tintLaw w ≤ v.rawLaw :=
  (withDensity_mono (.of_forall (v.tintFn_le w)) (g := 1)).trans_eq withDensity_one

instance : IsFiniteMeasure (v.tintLaw w) := ⟨(tint_le v w _).trans_lt (measure_lt_top ..)⟩

instance : (v.tintLaw w).InnerRegular := inner_of_le_finite (v.tint_le w)

lemma tint_full (h : w.lock 1 ≤ v.lock 1) : v.tintLaw w = v.rawLaw := by
  have : v.tintFn w = 1 := funext fun e =>
    (congrArg ENNReal.ofReal (lap_one_of_le v w h e)).trans ENNReal.ofReal_one
  rw [tintLaw, this, withDensity_one]

lemma lap_one_on {s} (o : IsOpen s) (h : v.tintLaw w s = v.rawLaw s) {e} (he : e ∈ s) :
    v.lap w e = 1 := by
  rw [tintLaw, withDensity_apply _ o.measurableSet] at h
  have a : (v.tintFn w) =ᵐ[v.rawLaw.restrict s] (fun _ => 1) :=
    ae_eq_of_ae_le_of_lintegral_le (.of_forall (v.tintFn_le w))
      (by rw [h]; exact measure_ne_top v.rawLaw s)
      measurable_const.aemeasurable (by rw [h, setLIntegral_one])
  have b := Measure.eqOn_open_of_ae_eq a o (continuous_tint ..).continuousOn continuousOn_const he
  exact (ENNReal.ofReal_eq_ofReal_iff (lap_nonneg ..) zero_le_one).mp
    (b.trans ENNReal.ofReal_one.symm)

lemma coprime_of_no_tint [TotalOnKit R] (h : v.tintLaw w Set.univ = 0) : w.Coprime v := by
  rw [tintLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff (v.continuous_tint w).measurable] at h
  refine w.coprime_of_path v fun s hs => ⟨w.lock s,(w.form_lock hs).symm,?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (v.isBoundedSize_total.nonneg _) le_rfl,
    ENNReal.ofReal_zero, ← v.lintegral_raw]
  have k : (fun e : v.Eval => e.loss (w.lock s).quot) =ᵐ[v.rawLaw] fun _ => 0 := by
    filter_upwards [h] with e he
    exact loss_lock_of_zero v w (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (lap_nonneg ..)) hs
  rw [lintegral_congr_ae k, lintegral_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

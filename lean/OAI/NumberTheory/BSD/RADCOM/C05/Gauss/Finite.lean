module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Topology.Instances.ZMod

/-!
# Finite uniform averages
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

/-- Uniform measure on a finite type. -/
def uniform (X : Type*) [MeasurableSpace X] : Measure X :=
  (Nat.card X : ℝ≥0∞)⁻¹ • Measure.count

variable {X Y : Type*}

section

variable [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]

instance : IsProbabilityMeasure (uniform X) := by
  refine ⟨?_⟩
  let := Fintype.ofFinite X
  rw [uniform, Measure.smul_apply, Measure.count_apply_finite _ (Set.toFinite _),
      Nat.card_eq_fintype_card, smul_eq_mul]
  simp
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

instance [MetricSpace X] [Zero X] : Nice (uniform X) where
  finite := inferInstance
  borel := by infer_instance
  sc := by infer_instance
  moments _ := Integrable.of_finite

omit [Finite X] [Nonempty X] in
theorem uniform_avg_eq [Nonempty X] [Fintype X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : X → V) :
    avg (uniform X) f = (Fintype.card X : ℝ)⁻¹ • ∑ x, f x := by
  have := FiniteDimensional.complete ℝ V
  rw [avg_eq Integrable.of_finite, uniform, integral_smul_measure, integral_count,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]

omit [Finite X] [Nonempty X] in
theorem uniform_avg_real [Nonempty X] [Fintype X] (f : X → ℝ) :
    avg (uniform X) f = 𝔼 x, f x := by
  rw [uniform_avg_eq, Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul,
    div_eq_inv_mul]

end

theorem Pleasant.finite [Finite X] [MetricSpace X] [Zero X]
    [PseudoMetricSpace Y] [Zero Y] (f : X → Y) : Pleasant f := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x ↦ dist (f x) 0)).bddAbove
  exact of_continuous continuous_of_discreteTopology (max b 0) 0 (le_max_right ..) fun x ↦ by
    rw [pow_zero, mul_one]
    exact (hb (Set.mem_range_self x)).trans (le_max_left ..)

section

variable (X Y : Type*) [MeasurableSpace X] [MeasurableSingletonClass X]

theorem uniform_singleton (x : X) :
    uniform X {x} = (Nat.card X : ℝ≥0∞)⁻¹ := by
  rw [uniform, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

variable [Finite X] [Nonempty X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Finite Y] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
theorem uniform_prod :
    uniform (X × Y) = (uniform X).prod (uniform Y) := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [uniform_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniform_singleton, uniform_singleton, Nat.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))

theorem uniform_pi (ι : Type*) [Fintype ι] :
    uniform (ι → X) = Measure.pi (fun _ ↦ uniform X) := by
  apply Measure.ext_of_singleton
  intro f
  rw [uniform_singleton, Measure.pi_singleton]
  simp [uniform_singleton, Nat.card_fun, ENNReal.inv_pow]

end

namespace SignMetric

scoped instance : MetricSpace (ZMod 2) :=
  TopologicalSpace.metrizableSpaceMetric _

end SignMetric

end
end OAI.NumberTheory.BSD.RADCOM.Gauss

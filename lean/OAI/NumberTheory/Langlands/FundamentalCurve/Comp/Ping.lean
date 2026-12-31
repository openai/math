module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonBin
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! Abundance from the horizon at the identity label. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open MeasureTheory.Langlands
open ArithmeticIntersections Filter _root_.MeasureTheory Set TimeGroup Multiplicative

theorem ping {R : Arith} {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] [Finite G] {m : PrimeMotion P G} (h : m.IsLevel) :
    Pulse {p | ∃ e, m.h p e = 1} (Nat.card G) := by
  intro w t pos lt
  have hw : kappa G (frontier (rect 0 w {1})) = 0 := by
    have cl : IsClopen ({1} : Set G) := ⟨isClosed_singleton,isOpen_discrete _⟩
    rw [rect, frontier_prod_eq, cl.frontier_eq, prod_empty, kappa]
    simp only [empty_union,Measure.prod_prod]
    have : (volume (frontier (Ioc (0:ℝ) w))) = 0 := by
      rw [frontier_Ioc pos]
      exact ((finite_singleton _).insert _).measure_zero _
    exact mul_eq_zero_of_left this _
  have H := HorizonLaw.bin h.horizon
    (measurableSet_rect (measurableSet_singleton _)) isCompact_closure_rect hw
  rw [kappa_real_rect, sub_zero,max_eq_left pos.le, haarProb_real_singleton, ← div_eq_mul_inv] at H
  filter_upwards [H.eventually (lt_mem_nhds lt)] with x b
  let s (p) := {a : G | (ofAdd (logPrime p-x), a) ∈ rect 0 w {1}}
  have eqn (p) (a : p ∈ m.retained) : (m.measure p) (s p) = P.law p (m.h p ⁻¹' s p) := by
    rw [m.measure_of_mem a, m.law_eq_map p (h.measurable_h p).aemeasurable,
      Measure.map_apply (h.measurable_h _) (Set.toFinite _).measurableSet]
  have fin : {p | (∃ e, m.h p e = 1) ∧ logPrime p ∈ Icc x (x+w)}.Finite :=
    (finite_logPrime_le (x+w)).subset fun p hp => hp.2.2
  refine ⟨fin.toFinset,fun p m => fin.mem_toFinset.mp m,b.le.trans ?_⟩
  change ∑' p, deltaPrime p * (m.measure p).real (s p) ≤ _
  rw [tsum_eq_sum (s := fin.toFinset)]
  · refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (deltaPrime_pos _).le ?_
    by_cases a : p ∈ m.retained
    · rw [Measure.real, eqn p a, ← Measure.real]
      exact measureReal_le_one
    rw [m.measure_of_notMem a]; simp
  · intro p z
    by_cases a : p ∈ m.retained
    · have e : m.h p ⁻¹' s p = ∅ := by
        refine eq_empty_of_forall_notMem fun j d => z (fin.mem_toFinset.mpr ?_)
        obtain ⟨⟨d : 0 < logPrime p-x, d' : logPrime p-x ≤ w⟩,u⟩ := mem_rect.mp d
        exact ⟨⟨j,u⟩,by linarith,by linarith⟩
      rw [Measure.real, eqn p a,e]; simp
    rw [m.measure_of_notMem a]; simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

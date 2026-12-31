module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Slosh
public import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.HotTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-! Supply of hot cells for each low reading. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open Filter _root_.MeasureTheory
open scoped Classical
open ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

variable {B : Base} [B.Regular] [B.R.GroupingEval]
variable {c : Cup G} {m : PrimeMotion B.P G}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem cell_sum (E : GField) (a b : TimeGroup G) (p : Nat.Primes)
    (cont : p ∈ m.retained → Continuous (m.h p))
    (test : G → ℝ) (hc : Continuous test) (low : ∀ x, test x ≤ 1)
    (hot : ∀ x, test x ≠ 0 → a / (Multiplicative.ofAdd (logPrime p),x) / b ∈ c.hot) :
    ∫ x, test x ∂(m.measure p) ≤
      ∑ i : AbovePrime E p, if c.Hit m b a ⟨p,i⟩ then (posts B ⟨p,i⟩).weight else 0 := by
  by_cases hp : p ∈ m.retained
  swap
  · simp [PrimeMotion.measure, hp, Hit]
  rw [m.measure_of_mem hp, m.law_eq_map p (cont hp).measurable.aemeasurable, integral_map (cont hp).measurable.aemeasurable
    hc.aestronglyMeasurable]
  let v (i : AbovePrime E p) := posts B ⟨p,i⟩
  have hg : (B.P.place p).Groups v := B.groups_prime _ _
  have f := hc.comp (cont hp)
  have he := hg.weight_integral (f.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  rw [show (B.P.place p).weight = 1 from B.weight_prime _, one_mul] at he
  refine he.le.trans (Finset.sum_le_sum fun i _ => ?_)
  have hsector := Arith.GroupingEval.evalSector (show (v i).SectorOf (B.P.place p) from ⟨_,_,hg,i,rfl⟩)
  split_ifs with hit
  · apply mul_le_of_le_one_right (v i).weight_pos.le
    refine (integral_mono ((f.comp hsector.continuous_expand).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const (1:ℝ)) (fun _ => low _)).trans ?_
    simp
  · have hzero (e : (v i).Eval) : (test ∘ m.h p) (e.expand (B.P.place p)) = 0 := by
      by_contra h
      exact hit ⟨hp,_,hsector.picks_expand e, hot _ h⟩
    simp only [hzero, integral_zero, mul_zero, le_refl]

theorem supply (E : GField) (horizon : m.Horizon)
    (cont : ∀ p ∈ m.retained, Continuous (m.h p))
    {e : ℝ} (he : e ≤ 1) (full : c.Full e) (b : TimeGroup G)
    {I : Type*} {l : Filter I} {z : I → TimeGroup G}
    (late : Tendsto (fun i => (z i).1.toAdd) l atTop) :
    ∀ᶠ i in l, ∃ F : Finset (Cell E), (∀ j ∈ F, c.Hit m b (z i) j) ∧
      (z i).scale * ((1-e) * c.poured.mass) ≤ ∑ j ∈ F, (posts B j).weight * c.due (z i) j := by
  have hh := (div_lt_iff₀' c.pos).mpr full
  have hn := div_nonneg (mul_nonneg (sub_nonneg.mpr he) c.mass_pos.le) c.pos.le
  filter_upwards [hot_test isOpen_interior hn hh horizon b late] with i hi
  obtain ⟨F,t,ct,low,hot,h⟩ := hi
  refine ⟨(F.sigma fun p => Finset.univ).filter _, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((div_lt_iff₀' c.pos).mp h).le (z i).scale_pos.le)
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (cell_sum E (z i) b p (cont p) (t p)
    (ct p) (low p) fun x hx => interior_subset (hot p x hx))
    (mul_pos (mul_pos (z i).scale_pos c.pos) (deltaPrime_positive p)).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact (mul_comm ..).le
  · exact (mul_zero _).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

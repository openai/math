module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# UI in thin intervals and on lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} [∀ i, Coherent (R i)]
  {A B : ∀ i, (R i).Bundle}

/-- Mono into UI family, small difference of rank and degree. -/
theorem UI.of_mono (h : UI U B)
    (m : ∀ᶠ i in U.f, ∃ f : Mor (A i).obj (B i).obj, f.Monic)
    (hr : Tendsto (fun i => (B i).rank - (A i).rank) U.f (𝓝 0))
    (hd : Tendsto (fun i => (B i).deg - (A i).deg) U.f (𝓝 0)) : UI U A := by
  apply ui_iff_deviation.mpr
  refine ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨K,k⟩ := h.rank
    refine ⟨K,?_⟩
    filter_upwards [m,k] with i hm hk
    obtain ⟨f,hf⟩ := hm
    exact ((A i).rank_le_of_monic (B i) hf).trans hk
  · obtain ⟨t,g⟩ := h.upper' ε hε
    refine ⟨t, ?_⟩
    filter_upwards [m,g] with i hm hi
    obtain ⟨f,hf⟩ := hm
    exact ((A i).dPlus_monic (B i) hf t).trans hi
  · obtain ⟨t,g⟩ := h.lower' _ (half_pos hε)
    have l := hd.sub (hr.const_mul t)
    rw [mul_zero,sub_zero] at l
    refine ⟨t, ?_⟩
    filter_upwards [m,g,l.eventually_le_const (half_pos hε)] with i hm hi e
    obtain ⟨f,hf⟩ := hm
    unfold Bundle.dNeg at hi ⊢
    linarith [(A i).dPlus_monic (B i) hf t]

namespace Place

variable {S : Arith} (v : S.Place) (a : ℝ)

private theorem lineCut (X : (v.lineBundle a).Cut) : X = ⊥ ∨ X = ⊤ := by
  rw [← X.range_incl]
  by_cases h : X.incl = 0
  · left; rw [h]; simp
  · right; exact (Mor.epic_to_tUnit h).range

private theorem dPlus_bound [Coherent S] :
    (v.lineBundle a).dPlus (v.weight*a) ≤ 0 := by
  let L := v.lineBundle a
  rw [Bundle.dPlus_eq_profit]
  refine L.degree.profit_le fun X => ?_
  change L.d X - (v.weight * a * Ranked.rk X : ℝ) ≤ (0 : ℝ)
  have he : Ranked.rk (⊤ : L.Cut) = 1 := ((Langlands.len S.G).sb_top _).trans S.rank_unit
  have hd : L.deg = _ := v.path_deg a
  rcases lineCut v a X with rfl|rfl
  · simp
  · rw [Bundle.d_top, he, hd, mul_one, ← EReal.coe_sub, sub_self]


private theorem dNeg_bound [Coherent S] :
    (v.lineBundle a).dNeg (v.weight*a) ≤ 0 := by
  rw [Bundle.dNeg, show (v.lineBundle a).rank = 1 from S.rank_unit,
      show (v.lineBundle a).deg = _ from v.path_deg a, mul_one, sub_self, sub_zero]
  exact v.dPlus_bound a

end Place

/-- UI for the lines as soon as their degrees are bounded. -/
theorem UI.lineBound (v : ∀ i, (R i).Place) (t : I → ℝ)
    (h : ∃ K, ∀ᶠ i in U.f, |(v i).weight * t i| ≤ K) :
    UI U (fun i => (v i).lineBundle (t i)) := by
  obtain ⟨K,k⟩ := h
  refine ui_iff_deviation.mpr ⟨⟨1,.of_forall fun i => (R i).rank_unit.le⟩,
    fun ε hε => ⟨K,k.mono fun i hi => ?_⟩,
    fun ε hε => ⟨-K,k.mono fun i hi => ?_⟩⟩
  · exact (Bundle.dPlus_antitone _ (abs_le.mp hi).2).trans
      ((v i).dPlus_bound _ |>.trans hε.le)
  · exact (Bundle.dNeg_monotone _ (abs_le.mp hi).1).trans
      ((v i).dNeg_bound _ |>.trans hε.le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

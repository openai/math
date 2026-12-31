module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# UI on lines of bounded degree (generalizing UIThin.lineBound)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

private theorem rank_eq {A : S.Bundle} (e : IsoA A.gen (tUnit S.G)) :
    A.rank = 1 := ((len S.G).iso e).trans S.rank_unit

private theorem simple [Coherent S] {A : S.Bundle} (e : IsoA A.gen (tUnit S.G)) :
    A.dPlus A.deg ≤ 0 ∧ A.dNeg A.deg ≤ 0 := by
  have hd : A.dPlus A.deg ≤ 0 := by
    rw [Bundle.dPlus_eq_profit]
    refine A.degree.profit_le fun X => ?_
    change A.d X - (A.deg * Ranked.rk X : ℝ) ≤ (0 : ℝ)
    have q : X = ⊥ ∨ X = ⊤ := by
      rw [← X.range_incl]
      by_cases h : X.incl ≫ₐ e.hom = 0
      · have : X.incl = 0 := by
          simpa using congrArg (· ≫ₐ e.inv) h
        left; rw [this]; simp
      · right
        have : X.incl.Epic := by
          simpa using (Mor.epic_to_tUnit h).seq e.inv_epic
        exact this.range
    rcases q with rfl | rfl
    · simp
    · have hr : Ranked.rk (⊤ : A.Cut) = 1 := ((len S.G).sb_top _).trans (rank_eq e)
      rw [Bundle.d_top, hr, mul_one, ← EReal.coe_sub, sub_self]
  rw [Bundle.dNeg, rank_eq e, mul_one, sub_self, sub_zero]
  exact ⟨hd, hd⟩

theorem UI.of_line [∀ i, Coherent (R i)] {A : ∀ i, (R i).Bundle} (C : ℝ)
    (e : ∀ᶠ i in U.f, Nonempty (IsoA (A i).gen (tUnit (R i).G)))
    (bd : ∀ᶠ i in U.f, |(A i).deg| ≤ C) : UI U A := by
  refine ui_iff_deviation.mpr ⟨⟨1,e.mono fun i h => (rank_eq h.some).le⟩,
    fun ε hε => ⟨C,?_⟩, fun ε hε => ⟨-C,?_⟩⟩
  · filter_upwards [e, bd] with i h k
    exact (Bundle.dPlus_antitone _ (abs_le.mp k).2).trans
      ((simple h.some).1.trans hε.le)
  · filter_upwards [e, bd] with i h k
    exact (Bundle.dNeg_monotone _ (abs_le.mp k).1).trans
      ((simple h.some).2.trans hε.le)

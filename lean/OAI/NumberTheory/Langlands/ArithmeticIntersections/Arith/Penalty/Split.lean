module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.DistSES
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Degree.HN

/-! Prize passes to one slope slice -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith}
section
variable [Coherent R]

private theorem step (U : R.Bundle) (t : ℝ) :
    ∃ A C i p, SES A U C i p ∧ U.dPlus t = A.deg - t * A.rank := by
  obtain ⟨x, hx⟩ := U.degree.exists_isOpt t
  have rat : U.Rational x := d_ne_bot.mp hx.ne_bot
  have h := hx.degree_eq
  rw [← dPlus_eq_profit, degree_apply, rat.d_eq_subbundle, EReal.coe_eq_coe_iff] at h
  exact ⟨_, _, _, _, rat.ses, by rw [h, show rat.subbundle.rank = rk x from rfl]; ring⟩

variable {U A C : R.Bundle} {i : Mor A.gen U.gen} {p : Mor U.gen C.gen}

private theorem profile {t : ℝ} (s : SES A U C i p) (h : U.dPlus t = A.deg - t * A.rank) :
    A.dNeg t = 0 ∧ C.dPlus t = 0 ∧
    A.dPlus 0 + C.dPlus 0 ≤ U.dPlus 0 ∧
    A.dNeg 0 + C.dNeg 0 ≤ U.dNeg 0 := by
  have ha (x : ℝ) : A.dPlus x ≤ U.dPlus x := by
    obtain ⟨_, _, _, _, e⟩ := s
    exact dPlus_monic _ _ e.monic _
  have hc (x : ℝ) : C.dNeg x ≤ U.dNeg x := by
    obtain ⟨_, _, _, _, e⟩ := s
    exact dNeg_epic _ _ e.epic _
  have az : A.dNeg t = 0 := by
    apply le_antisymm _ (dNeg_nonneg ..)
    rw [dNeg, ← h]
    exact sub_nonpos.mpr (ha t)
  have cz : C.dPlus t = 0 := by
    apply le_antisymm _ (dPlus_nonneg ..)
    specialize hc t
    rw [dNeg, dNeg, h, s.deg, s.rank] at hc
    linarith
  refine ⟨az, cz, ?_⟩
  have eq :
      A.dNeg 0 + C.dNeg 0 ≤ U.dNeg 0 ↔
      A.dPlus 0 + C.dPlus 0 ≤ U.dPlus 0 := by
    rw [dNeg, dNeg, dNeg, s.deg]; constructor <;> intros <;> linarith
  rcases le_total t 0 with ht|ht
  · rw [eq, and_self]
    exact (add_le_add (ha 0) ((C.dPlus_antitone ht).trans cz.le)).trans (add_zero _).le
  · rw [← eq, and_self]
    exact (add_le_add ((A.dNeg_monotone ht).trans az.le) (hc 0)).trans (zero_add _).le

omit [Coherent R] in
private theorem graded (s : SES A U C i p) (X : U.Cut) :
    U.d X ≤ A.d (i.pull X) + C.d (p.push X) := by
  have h := U.d_add_d_le X i.range
  rw [s.d_range, ← i.push_pull, s.d_push, s.short.exact.range, ← p.pull_push,
    s.d_pull, add_assoc, add_comm (C.d _), add_comm (U.d X)] at h
  exact (EReal.addLECancellable_coe _).add_le_add_iff_left.mp h
end

namespace Query

variable [ChargeTensorAPI] [Ambient R] {q : Query R}
    {l m : ℝ} {U : R.Bundle} {T : (q.P.tensor U).Cut}

private def bill (q : Query R) (l m : ℝ) (U : R.Bundle) (T : (q.P.tensor U).Cut) : ℝ :=
  m * U.rank + q.P.rank * U.dPlus 0 + l * q.err T

private theorem shortfall (hl : 0 ≤ l)
    (h : ¬ (0 < U.rank ∧ q.Fit l m U T)) :
    (q.P.tensor U).d T ≤ ↑(bill q l m U T) ∧
    (0 < U.rank → (q.P.tensor U).d T < ↑(bill q l m U T)) := by
  rcases (nonneg_rank U).eq_or_lt with e|e
  · refine ⟨(q.expense _ _).trans (EReal.coe_le_coe_iff.mpr ?_), fun hp => (hp.ne e).elim⟩
    rw [bill, ← e, mul_zero, zero_add]
    exact le_add_of_nonneg_right (mul_nonneg hl (q.err_nonneg T))
  · have lt : (q.P.tensor U).d T < ↑(bill q l m U T) :=
      lt_of_not_ge (fun he => h ⟨e, he⟩)
    exact ⟨lt.le, fun _ => lt⟩

theorem Fit.slice (h : q.Fit l m U T) (hu : 0 < U.rank) (hl : 0 ≤ l) (t : ℝ) :
    ∃ (V : R.Bundle), ∃ Y, 0 < V.rank ∧ q.Fit l m V Y ∧
    V.dPlus 0 ≤ U.dPlus 0 ∧ V.dNeg 0 ≤ U.dNeg 0 ∧
    (V.dPlus t = 0 ∨ V.dNeg t = 0) := by
  obtain ⟨A, C, i, p, s, hp⟩ := step U t
  obtain ⟨az, cz, d, d'⟩ := profile s hp
  let a := (q.P.gen ◁ₐ i).pull T
  let c := (q.P.gen ◁ₐ p).push T
  by_cases ha : 0 < A.rank ∧ q.Fit l m A a
  · exact ⟨A, a, ha.1, ha.2,
      (le_add_of_nonneg_right (dPlus_nonneg ..)).trans d,
      (le_add_of_nonneg_right (dNeg_nonneg ..)).trans d', Or.inr az⟩
  by_cases hc : 0 < C.rank ∧ q.Fit l m C c
  · exact ⟨C, c, hc.1, hc.2,
      (le_add_of_nonneg_left (dPlus_nonneg ..)).trans d,
      (le_add_of_nonneg_left (dNeg_nonneg ..)).trans d', Or.inl cz⟩
  obtain ⟨ha1, ha2⟩ := shortfall hl ha
  obtain ⟨hc1, hc2⟩ := shortfall hl hc
  have pair : bill q l m A a + bill q l m C c ≤ bill q l m U T := by
    unfold bill
    have e : q.err a + q.err c ≤ q.err T := q.err_ses s.short T
    rw [s.rank]
    linarith only [mul_le_mul_of_nonneg_left d (nonneg_rank q.P), mul_le_mul_of_nonneg_left e hl]
  have both := le_trans (EReal.coe_le_coe_iff.mpr pair) (le_trans h (graded (s.left q.P) T))
  rw [EReal.coe_add] at both
  rw [s.rank] at hu
  exfalso
  apply both.not_gt
  by_cases hz : 0 < A.rank
  · exact lt_of_le_of_lt (add_le_add le_rfl hc1) (EReal.add_lt_add_right_coe (ha2 hz) _)
  · exact lt_of_le_of_lt (add_le_add ha1 le_rfl) (EReal.add_lt_add_left_coe (hc2 (by linarith)) _)

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

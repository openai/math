module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# On the definition of UI (Paper 1, amb:limits)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}

open Filter MeasureTheory

section

variable {S : Arith} [Coherent S] (A : S.Bundle)

/-- All continuous tests of at most linear growth are integrable for the
slope law (cf. convergence against these tests in PassLaw). -/
theorem slope_integrable_test {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (bd : ∀ x, ‖f x‖ ≤ C * (1 + |x|)) : Integrable f A.slope := by
  have h : Integrable (fun x => x) A.slope := A.degree.hn_l1
  exact (((integrable_const 1).add h.abs).const_mul C).mono' hf.aestronglyMeasurable (.of_forall bd)

theorem slope_integrable_tail (t : ℝ) :
    Integrable (fun x => max (|x|-t) 0) A.slope := by
  have h : Integrable (fun x => x) A.slope := A.degree.hn_l1
  exact (h.abs.sub (integrable_const t)).sup (integrable_const 0)

theorem escape_eq_tail {t : ℝ} (ht : 0 ≤ t) :
    A.escape t = ∫ s, max (|s| - t) 0 ∂A.slope := by
  have := DeviationAPI.proof
  have h : Integrable (fun x => x) A.slope := A.degree.hn_l1
  rw [Bundle.escape, A.dPlus_integral, A.dNeg_integral, ← integral_add]
  · congr 1
    funext s
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, max_eq_right (show -t - s ≤ 0 by linarith), add_zero]
    · rw [abs_of_nonpos hs, max_eq_right (show s - t ≤ 0 by linarith), zero_add]
      rw [show -t - s = -s - t by ring]
  · exact (h.sub (integrable_const t)).sup (integrable_const 0)
  · exact ((integrable_const (-t)).sub h).sup (integrable_const 0)

end

/-- UI iff bounded rank and tails tend to zero (the iterated lim formulation
of `amb:ui` written with "eventually"; recall U is an ultrafilter).
For integrability see `slope_integrable_tail`. -/
theorem ui_iff_tails [∀ i, Coherent (R i)] (A : ∀ i, (R i).Bundle) :
    UI U A ↔ (∃ c, ∀ᶠ i in U.f, (A i).rank ≤ c) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ i in U.f,
        (∫ s, max (|s| - t) 0 ∂(A i).slope) ≤ ε := by
  constructor
  · intro h
    refine ⟨h.rank, fun ε hε => ?_⟩
    filter_upwards [eventually_ge_atTop 0, h.eventually_escape ε hε] with t ht h
    simp only [← escape_eq_tail _ ht]
    exact h
  · rintro ⟨r,h⟩
    refine UI.of_escape r fun ε hε => ?_
    obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and (h ε hε)).exists
    exact ⟨t, by simp only [escape_eq_tail _ ht]; exact h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

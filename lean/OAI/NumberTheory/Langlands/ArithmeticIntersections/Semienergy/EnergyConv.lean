module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.Profile.Conv

/-! Iterated sharp energy inequality (P1 stabilization:triple). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Semienergy

open scoped ENNReal
open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {E : (TimeGroup G → ℝ) → ℝ≥0∞}

theorem add_sum_convolve (h : Semienergy E) {ι : Type*} (s : Finset ι)
    (H : Profile G) (A B : ι → Profile G) (hH : E H ≠ ∞)
    (hA : ∀ i ∈ s, E (A i) ≠ ∞) (hB : ∀ i ∈ s, E (B i) ≠ ∞) :
    E ((H + ∑ i ∈ s, (A i).convolve (B i) : Profile G).toFun) ^ ((1 : ℝ) / 2) ≤
      E H ^ ((1 : ℝ) / 2) + ∑ i ∈ s, (E (A i) * E (B i)) ^ ((1 : ℝ) / 2) := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← add_assoc]
    simp only [Finset.forall_mem_insert] at hA hB
    let F := H + (A i).convolve (B i)
    have hstep : E F ^ ((1 : ℝ) / 2) ≤
        E H ^ ((1 : ℝ) / 2) + (E (A i) * E (B i)) ^ ((1 : ℝ) / 2) :=
      h.add_conv H.isSignal H.nonneg hH (A i).isSignal (A i).nonneg hA.1
        (B i).isSignal (B i).nonneg hB.1
    have hF : E F ≠ ∞ := by
      have h1 := hA.1
      have h2 := hB.1
      intro hf
      rw [hf, ENNReal.top_rpow_of_pos (by norm_num)] at hstep
      exact hstep.not_gt (by finiteness)
    exact (ih F hF hA.2 hB.2).trans (add_le_add hstep le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Semienergy

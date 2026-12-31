module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

/-! Germs for arithmetic prime places. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {R : Arith}

instance : HasPrimeEvals (PrimePlaces R) where
  PEval P := P.Eval
  space _ _ := inferInstance
  pLaw P := P.law

instance (P : PrimePlaces R) : ProbEvals P where
  isProb p := inferInstanceAs (IsProbabilityMeasure (P.law p))

namespace PrimeMotion

variable {P : PrimePlaces R} {G : Type} (m : PrimeMotion P G)

open Classical in
/-- Prime motion viewed as sample, selecting all evaluations at retained primes. -/
def sample : Sample P G where
  h := m.h
  sel p := if p ∈ m.retained then Set.univ else ∅

@[simp] lemma sample_h : m.sample.h = m.h := rfl

@[simp] lemma mem_sample_sel (p) (e) : e ∈ m.sample.sel p ↔ p ∈ m.retained := by
  by_cases hp : p ∈ m.retained <;> simp [sample, hp]

@[simp] lemma mem_sample_event (i) : i ∈ m.sample.event ↔ i.1 ∈ m.retained :=
  m.mem_sample_sel _ _

@[simp] lemma sample_uses : m.sample.uses = m.retained := by
  ext p
  have : Nonempty (PEval P p) := inferInstanceAs (Nonempty (P.Eval p))
  change (∃ e, e ∈ m.sample.sel p) ↔ _
  simp

lemma selected_sample (γ : ReturnGerm P) :
    γ.Selected m.sample ↔ ∀ᶠ i in γ.filter, i.2.1 ∈ m.retained := by
  simp only [ReturnGerm.Selected, mem_sample_event]

end PrimeMotion

end OAI.NumberTheory.Langlands.ArithmeticIntersections

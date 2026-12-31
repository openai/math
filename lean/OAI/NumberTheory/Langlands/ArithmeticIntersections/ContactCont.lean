module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Contact
import OAI.Analysis.Langlands.CorrConv

/-!
# Continuity of contact
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

lemma continuous_primeCorr {f g : TimeGroup G → ℝ} (hf : IsSignal f) (hg : IsSignal g) (q) :
    Continuous (primeCorr f g q) :=
  (hf.continuous_mulCorr (μ := TimeGroup.kappa G) hg).comp (continuous_primeShift q)

lemma continuous_contact (p : Nat.Primes) (f : Profile G) :
    Continuous (fun y => contact p y f) := by
  obtain ⟨t, ht⟩ := exists_primeCorr_eq_zero p f
  simp_rw [contact_eq_sum ht]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_primeCorr f.signal.isSignal f.signal.isSignal _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

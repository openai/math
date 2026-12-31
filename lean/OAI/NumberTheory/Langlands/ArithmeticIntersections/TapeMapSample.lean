module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample

/-!
# Extending samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R S : Arith} {P : PrimePlaces R} {G : Type}

def Sample.extend (s : Sample P G) (m : Arith.Map R S) (Q : PrimePlaces S) :
    Sample Q G where
  h p := s.h p ∘ m.eval _ _
  sel p := m.eval _ _ ⁻¹' s.sel p

lemma PrimeMotion.sample_extend (d : PrimeMotion P G) (m : Arith.Map R S)
    (Q : PrimePlaces S) :
    (d.extend m Q).sample = d.sample.extend m Q := by
  unfold Sample.extend sample
  congr 1
  ext p e
  change e ∈ (d.extend m Q).sample.sel p ↔ m.eval _ _ e ∈ d.sample.sel p
  rw [mem_sample_sel, mem_sample_sel]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections

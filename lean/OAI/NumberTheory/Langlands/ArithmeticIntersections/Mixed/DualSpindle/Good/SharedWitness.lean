module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DualNarrow
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-!
# Scalar and Artin levels on one tape
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle

variable [PNT.PrimeTheorem] [Tape.Label.ArtinAPI] [DualSpindleAPI]

/-- On the primal tape narrowed to any smaller positive bandwidth,
one has phases witnessing the scalar and all Artin motions. -/
public theorem Good.shared_witness {B : Base} {d : DualSpindle B} (g : d.Good)
    {L : ℝ} (h : L ≤ 0.54) (hL : 0 < L) :
    let t := d.tape.narrow h
    t.Full ∧ t.mult = 1 ∧
    (∃ l : t.Label Unit, l.Phase (PrimeMotion.trivial B.P Unit Set.univ)) ∧
    ∀ F, ((d.label F).narrow h).Phase (B.artin F) := by
  have := g.primal
  have a (F) := (g.laws.artin F).back h hL
  refine ⟨(a ⊥).full,rfl,?_,fun F => (a F).phase⟩
  rw [← (a ⊥).uses]
  exact ⟨_,(a ⊥).tape.trivial_phase Unit⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle

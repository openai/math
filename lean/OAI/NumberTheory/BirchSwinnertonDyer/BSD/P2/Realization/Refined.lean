module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SoundPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.RefinedProof

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization

open P3

variable {I : Type} [Finite I] [LinearOrder I] {x y : I}

theorem adjugate (R : Realization) [R.World] (z : ℝ) (p : Nat.Primes)
    (B : AxBlock (Refinement.Axis z) I) (h : Twins x y) :
    (R.phaseActions z p 1 B).Adjugate ((R.refining z p p).sounder 1 B) h.ne := by
  exact P3.Adj.refined_proof (R.refining z p p) B h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

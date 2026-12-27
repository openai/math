module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Thesis


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization

open P3

/-- Phase actions on the refined matrix sheaf. -/
@[no_expose] noncomputable def phaseActions (R : Realization) [R.World]
    (z : ℝ) (p : Nat.Primes) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Refinement.Axis z) I) :
    PhaseActions p n (((R.refining z p p).fplus n).mat B) := by
  exact ((R.refining z p p).exists_phaseActions n B).choose

end BSD.P2.Realization

namespace BSD.P3.Refinement
open P2

abbrev phaseActions {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
    (M : Refinement R z p p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I) :
    PhaseActions p n ((M.fplus n).mat B) :=
  R.phaseActions z p n B

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer

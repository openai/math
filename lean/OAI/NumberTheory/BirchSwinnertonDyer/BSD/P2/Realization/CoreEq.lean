module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Split
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore

/-! Reveal the mask definition within the implementation. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4.Masks

lemma mask_eq (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
    {I : Type} [Finite I] (T : Table s.P s.a I) (A : Set I) :
    R.mask x s T A = R.jetSplit x ((T.deck s).job Aᶜ) ((T.deck s).job A) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

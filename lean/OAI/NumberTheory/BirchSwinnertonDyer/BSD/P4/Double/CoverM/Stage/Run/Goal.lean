module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Run.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Climax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Onstage

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

theorem Stage.Run.goal (r : P.Run b B) (F : N.toModelPlan.Forest)
    (h : ∀ i, (F.plan N.toModelPlan).Allows (B i)) : r.Goal := by
  obtain ⟨a⟩ := P.cameo
  exact a.goal r F h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

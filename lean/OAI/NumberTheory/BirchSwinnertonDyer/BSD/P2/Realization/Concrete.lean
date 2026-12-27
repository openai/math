module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.KitSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Assembly

/-!
# Edge kits for refined bare scalar

Exports `R.edgeSystem` and in particular heavy vanishing
at the QSlot level
(`(R.edgeSystem _ _ _ _ hij).killed_of_heavy`, or
`.heavy` with a phase-pair event).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3

universe u

variable (R : Realization) [R.World] (z : ℝ) (p : Nat.Primes) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Refinement.Axis z) I)

/-- System of edge kits on tests of the refined bare scalar,
at axes `i` and `j`. -/
noncomputable def edgeSystem {i j : I} (hij : i ≠ j) :
    PhaseActions.EdgeSystem.{u} (R.phaseActions z p n B) hij := by
  exact (R.refining z p p).pairSystem n B hij

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

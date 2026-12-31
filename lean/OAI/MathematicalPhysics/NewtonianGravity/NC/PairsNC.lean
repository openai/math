module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Pairs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.NC.CLM

/-!
# Numerical change of block coordinates
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Two Three

variable {d : ℕ} {α : Type*} {C : Ctx α} {m : Mode}

@[nc] theorem RunsR.pairsPC {x : α → Pairs d ℝ} (h : RunsR m C x) :
    RunsR m C (fun a => Three.pairsPC d (x a)) := by
  change RunsR m C (fun a => (fun i => x a (.inl i), fun i => x a (.inr i)))
  exact RunsR.pair (.pi fun i => h.apply (.inl i)) (.pi fun i => h.apply (.inr i))

@[nc] theorem RunsR.pairsPC_symm {x : α → PC d} (h : RunsR m C x) :
    RunsR m C (fun a => (Three.pairsPC d).symm (x a)) := by
  refine RunsR.pi (x := fun a => (Three.pairsPC d).symm (x a)) ?_
  rintro (i | i)
  · exact h.fst.apply i
  · exact h.snd.apply i

theorem NCConst.pairsPC (d : ℕ) :
    NCConst (Three.pairsPC d).toContinuousLinearEquiv.toContinuousLinearMap := by
  intro _ _
  exact RunsR.clm fun _ hx => hx.pairsPC

theorem NCConst.pairsPC_symm (d : ℕ) :
    NCConst (Three.pairsPC d).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  intro _ _
  exact RunsR.clm fun _ hx => hx.pairsPC_symm

end OAI.MathematicalPhysics.NewtonianGravity.NC

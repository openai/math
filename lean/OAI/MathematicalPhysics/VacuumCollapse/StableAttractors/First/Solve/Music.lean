module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheel

/-!
# Macro multiplier for D
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

def levels [Cut] : Set ℝ := {0.505, 30, (baseReg : ℝ) - 1, (baseReg : ℝ)}

/-- Intended for the macro family `wheel`. Performance guaranteed by `music_good`
(`MusicAPI`), for the ordered parameter choices (`UsuallyT`). -/
def music [Cut] [Trial] : X 4 → Score :=
  Classical.epsilon
    (Performance (depth / 100) per bank wheel (fun t => (anchor t).ref) cube levels)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

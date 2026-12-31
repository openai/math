module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalSolution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Sky

/-!
# Solution data from a restored scene
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

set_option autoImplicit false
noncomputable section

open SmoothBranching

def sol {S : Scene} (d : Deck S) (p : Place S.N) (σ : V 3 → p.M) : Solution where
  M := p.M
  N := S.N
  g := p.g
  R := Set.univ
  sky := d.sky p
  σ := σ
  γ i := tangentMap S.N p.M p.e ∘ S.γ i
  a := S.a

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

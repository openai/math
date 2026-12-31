module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnaRedAPI

/-!
# Computable cylinder: workspace API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

public section

open Filter World

class FermiGO [Run] [Chambers] : Prop where
  success : ∀ᶠ n in atTop, ∀ w : Workspace, w.Good →
    BoxMatchGerm w.g w.ic iCoords (Chambers.gi n) → w.g.data w.σ = Run.d n →
    ∀ M, w.g.MG M w.σ → M ⊆ w.P →
    ∀ p a γ f scr, w.Chip p M true false a γ → Obs.Tracker w p M γ →
      Obs.Jacobi f scr w.g M a γ →
      FermiComputable w.g M w.σ γ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

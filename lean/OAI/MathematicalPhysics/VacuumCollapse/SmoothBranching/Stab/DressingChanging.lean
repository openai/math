module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Deform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed

/-!
# Tuning workshops before stabilization

For the spectral nudges. Here it's important that we can preselect the
number of wires and the meter board, and then widen the tape box
arbitrarily.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

open Cal Ultra Topology

class Changing [Tracks] [Stage] [Cusp.Engine] : Prop where
  changeable {e : Env} {s} :
    Rendered e false s →
    ∃ (c : Cmd) (n : ℕ) (B : Finset Meter), Keyed e s.site c ∧
      ∀ R > 0, ∃ (a : Atelier e.θ n B) (U V : Set (View B)),
        a.Chart ⟨s, c⟩ R U V ∧
        ∀ p : Hy Page, Near (𝓝 0) p → Port.Nudge e s (a.play (p, 0)).toShow

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

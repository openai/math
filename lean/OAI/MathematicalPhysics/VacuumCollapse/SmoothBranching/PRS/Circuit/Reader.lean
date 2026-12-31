module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSignal

/-!
# Reading the circuit badge

Interface between macro certification and smooth relay solve with
physical border.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false

public section

open Stab.Port.Control Replay Ultra Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- On-site solver. One physical band works for the entire test and
is compatible with arbitrarily late finite-lag cutoffs. -/
class ReaderAPI : Prop where
  reader (w : Theater) (d : Hy (Bool → ℝ)) (side border : Bool)
      (n : Hy ℕ) (t : Hy unitInterval) (j : Hy ℕ) (D C : Hy ℝ) :
    w.Online → Tame w.scale.sub (w.site.form d side).P →
    Ev (Badge n t j D C w.site) → Near atTop j → C ≲[w.scale.sub] 1 →
    ∃ b : Hy Band, Ev (b.active = border) ∧
      ∀ z : Hy ℂ, Ev (Test n w.site.ticks t D w.site.height d border z) →
      ∀ N : Hy ℕ, Ev (2 ≤ N) →
      ∃ k : Hy Kit, Ev (k.N = N ∧ k.band = b) ∧
        Armed w.scale (w.site.form d side) k z (Margin w.site.ticks D z)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

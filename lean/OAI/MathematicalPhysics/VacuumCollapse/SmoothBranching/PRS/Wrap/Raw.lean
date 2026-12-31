module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical

/-!
# The cylinder operator on a solution in physical variables

A low-level interface used for the spherically symmetric models (including
the interior filling). It only uses local field equations and a global bound
on brightness; it does not assert uniqueness or assume damping. See PRS I.B,
I.C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Render.Gas
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class RawAPI : Prop where
  /-- Signed root solving homogeneous transport and Einstein's equation.
  Then its square solves normalized transport, and the seed with this choice
  of brightness has vanishing Einstein-density defect. -/
  raw {d : Seed} {b : Light}
    (hg : Good d.1)
    (hc : IsCd 2 d.1)
    (hb : (phaseGauge 1 1).mem b)
    (ht : d.2 = fun y => b (tx 0 y))
    (hl : ∀ x p, x ≠ 0 → p ≠ 0 → liouville (met d.1) (promote 1 b) x p = 0)
    (he : ∀ x, x ≠ 0 →
      Coord.ricci (met d.1) x = tensor (met d.1 x) (promote 1 b x ^ 2)) :
    SolWith d.1 (d.2 ^ 2) 0 (b ^ 2) ∧ grav d.1 = stressOf d.1 (b ^ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

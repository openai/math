module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.WaveTest

/-!
# Compilation problem

Turning the geometric evolution into an analytic Rf system.
We ask for all the hypotheses on that system (including dispersion,
perturbed symmetrizer, and angular-order zero), plus

* an exact law for reading it as geometry;
* wave tests for making a statistical model.

The input auxiliary response mechanism is at ordinary level; the
canvas may be nonstandard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open Ultra

class CompilerAPI : Prop where
  compile [Freq] [Later] {r : Reply} {c : Hy Canvas} :
    r.Law → Canvas.Valid r.resp c →
    ∃ s : Hy (Sys I layout), Good s ∧ Image r.resp c s ∧ WaveTest c s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

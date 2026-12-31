module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

open Stabilization

/-! Comparing regular wave-return machines on a fixed shop. -/

set_option autoImplicit false

public section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

class ComparisonAPI : Prop where
  solve_diff {I : Type} [Fintype I] {l : Machine I} {P r r' s : ℝ} {v : Hy (Machine I)}
      {c : Shop}
      (h : l.Similar r v) (he : l.Established P r')
      (hh : threshold ≤ r) (hl : r ≤ r')
      (hc : l.Fit c) (hv : Ev (v.Fit c)) (hp : c.Periodic P)
      (lo : 22 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r')
      {x : Hy (Phase (I → ℝ))} {f : Hy (Ground (I → ℝ))}
      (hx : x ≲g[c.state (s+1) 0] 1) (hf : f ≲g[c.force (s+1) (Icc 0 P)] 1) :
    v.solve c 0 P (x,f) - l.solve c 0 P (x,f) ≺₀g[Wave s (Icc 0 P)] 1
  persistent {I : Type} [Fintype I] [DecidableEq I] {l : Machine I}
      {P r s β : ℝ} {v : Hy (Machine I)} {c : Shop}
      (h : l.Similar r v) (he : l.Established P r) (hp : Ev (v.Periodic P))
      (hc : l.Cold c P s β) :
    ∃ α < β, l.Cold c P s α ∧ Ev (v.Cold c P s α)

namespace Similar
open Stabilization.Branching.Ha.Machine.Similar
export ComparisonAPI (solve_diff persistent)
end Similar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

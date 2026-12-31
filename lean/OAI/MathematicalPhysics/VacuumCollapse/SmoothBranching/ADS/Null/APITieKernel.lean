module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam

/-!
# Further kernel estimates

Here the scale hypotheses are just bounds on the two frequencies,
and no deformations are involved.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

variable [Request] [Design]

structure KernelExact [Moment] [Horizon] [StagePt] [TieSym]
    (s : Tile) (k p : ℝ) : Prop where
  continuous : Continuous (fun v : ESU × ESU × ESU => tieKernel s k p v.1 v.2.1 v.2.2)
  per_x (y z : ESU) : Per (fun x => tieKernel s k p x y z)
  per_y (x z : ESU) : Per (fun y => tieKernel s k p x y z)
  per_z (x y : ESU) : Per (tieKernel s k p x y)
  support {x y z : ESU} : tieKernel s k p x y z ≠ 0 →
    s.weight y * smoothSign k y ≠ 0 ∧
    OnDeck s.chart x ∧ OnDeck s.chart y ∧ OnDeck s.chart z

class TieKernelAPI [Scene] [Mosaic] [Stage] [TieSym] : Prop where
  kernel_exact [Span] {s : Hy Tile} {k p : Hy ℝ}
      (h : Ev (1 ≤ k ∧ k ≤ p ∧ s ∈ tiles k)) :
    Ev (KernelExact s k p)

  kernel_est [Span] {s : Hy Tile} {k p : Hy ℝ}
      (h : Ev (1 ≤ k ∧ k ≤ p ∧ s ∈ tiles k)) (x y z : Hy ESU) (j : ℕ) :
    ‖tieKernel s k p x y z‖ ≲
      k ^ 3 * p ^ 4 /
        (1 + k * s.aperture k * cdist x y + p * s.aperture k * cdist y z) ^ j

export TieKernelAPI (kernel_exact kernel_est)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

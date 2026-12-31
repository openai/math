module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectTemplate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec

/-!
# Input to optical selection

The metric fields here are *initial slabs* in the notation of `Kerr.Spec`.
`Prototype` is at the spinning scale; `Run` will describe a family as
actually realized.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology

open Kerr

/-- Prototype at spinning scale. A single metric is used, close to stationary
metric parameter `p`, error at most `η`. Scale of edge variation is `τ`. -/
structure Prototype (N : ℕ) extends Patterns N where
  g : V 4 → Mat 4 4
  p : V 4
  η : ℝ
  τ : ℝ

variable {N : ℕ}

/-- Applicability at tolerance `ε` to a template. -/
structure Prototype.Approximates (P : Prototype N) (k : ℕ) (t : Template N)
    (ε : ℝ) : Prop where
  reg : P.Reg
  input : Input k P.p P.g P.η
  η_pos : 0 < P.η
  τ_pos : 0 < P.τ
  τ_le : P.τ ≤ ε
  tiny : ‖P.p‖ + P.η ≤ ε * P.τ
  aligned : P.η ≤ ε * rad (Model.spin P.p)
  band : |t.n0 ⬝ᵥ dir (Model.spin P.p)| ≤ 0.01
  shape : P.Matches t P.τ ε

/-- Actual family. -/
structure Run extends Patterns 3 where
  g : ℝ × V 3 → V 4 → Mat 4 4

/-- Coarse comparison (we also ask for smoothness
on quadruples). Note no Lipschitz *difference*
control is needed here. -/
structure Run.CloseTo (R : Run) (k : ℕ) (S : Run) (δ : ℝ) : Prop where
  shape : R.Close S.toPatterns δ
  slab : ∀ w ∈ box 3, InClose k (R.g w) (S.g w) δ

/-- The actual family must approximate a plane in the prototype to sufficient
tolerance and be admissible (at the original error `η`) for the solver.
This time we ask for the metric to vary *slowly*, a small Lipschitz constant
in amplitude and steering parameters. -/
structure Run.Near (R : Run) (k : ℕ) (P : Prototype N) (u : Tilt N)
    (δ : ℝ) : Prop where
  reg : R.Reg
  input : ∀ w ∈ box 3, Input k P.p (R.g w) P.η
  shape : R.Close (P.tilt u) δ
  slab : ∀ w ∈ box 3, InClose k (R.g w) P.g δ
  slow : ∀ w ∈ box 3, ∀ w' ∈ box 3, InClose k (R.g w) (R.g w') (δ * dist w w')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

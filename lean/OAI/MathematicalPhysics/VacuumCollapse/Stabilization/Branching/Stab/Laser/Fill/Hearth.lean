module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopMachine
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# Auxiliary mild exterior of the filled wedge

In addition to the actual fill, this construction supplies an auxiliary
model on the exterior of the wedge. In particular:

* On a small cap, on the part exterior to the refined wedge, we have
  **exact agreement** of the wave coefficients. Evolution on this cap
  makes sense also for the model (no inflow across its edge).
* The model is periodic and everywhere mild (no fast scale).
* It has an exact supported resolvent at moderately high regularity,
  with bound at this same regularity. The support condition is vanishing
  on the refined wedge.

The last is because on this support we can arrange strict thermal gain
and global exponential stability, by which we can also solve the nonlinear
correction problem for the actual fill.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.Wedge SmoothBranching.Wedge SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

/-- The auxiliary models. -/
class Aux [Keys] where
  hearth (e : Cal.Env) : Hy (Cue e → Machine SymIx)

export Aux (hearth)

/-- Chamber exterior to a spacetime domain, by way of the inner
vanishing requirement on its replicated slices. -/
def shop (D : Set (V 4)) : Shop where
  out := ball 0.133
  st := ballStencil
  inner := replicate D

variable {ι : Type} [Fintype ι]

/-- Regular machine without stabilization terms. -/
structure Quiet (P : ℝ) (c : Shop) (r C : ℝ) (l : Machine ι) : Prop where
  actual : l.choice = .actual
  noDelay : l.NoDelay
  k : l.k = 0
  echo : l.Periodic P
  tper : ∀ t, Micro.TPer (l.lc t)
  good : ∀ x, WJ.GoodA (l.lc.uncurry x).a
  repeat_shop : c.Periodic P
  regular : l.Regular c r univ C

/-- Pointwise bounded jets and uniform hyperbolicity. -/
structure Calm (l : Hy (Machine ι)) (x : Hy (V 4)) : Prop where
  jet : JetAt .base 200000 1 l.lc.uncurry x
  limit : ∃ A : Mat 4 4, WJ.GoodA A ∧ Near (𝓝 A) (l.lc.uncurry x).a

/-- Uniform exterior exact monodromy inversion. -/
def Inverts (P : ℝ) (c : Shop) (s r C : ℝ) (l : Machine ι) : Prop :=
  ∀ z : ℂ, r ≤ ‖z‖ → ∀ M y, (c.state s 0).cx y M →
    ∃ x, (c.state s 0).cx x (C*M) ∧ z • x - Cx.map (l.cycle c 0 P) x = y

/-- The auxiliary guarantee. `Q` is the actual equation's local coefficients,
`cap` uses the rim of level -1 and `wd` the corresponding refined wedge.
The no-inflow property at the edge is stated pointwise so it can be used
also in models with modified coefficients on patches away from this edge.
-/
structure Hearth (θ : Turf) (P γ : ℝ)
    (Q : Hy (V 4 → WJ.LC ι ℝ)) (cap : Set (V 4)) (wd : Hy (Set (V 4)))
    (l : Hy (Machine ι)) : Prop where
  quiet : ∃ C : Hy ℝ, C ≲ 1 ∧ Ev (Quiet P (shop wd) (θ.S + θ.B) C l)
  calm (x : Hy (V 4)) : Calm l x
  cap_step : Ev (∀ x ∈ closure cap, PDE.PastStep l.g (closure cap) x)
  cap_past : Ev (Shop.Past l.g univ (replicate cap))
  agrees : Ev (EqOn l.lc.uncurry Q (cap \ wd))
  inverse : ∃ C : Hy ℝ, C ≲ 1 ∧ Ev (Inverts P (shop wd) (θ.S + 150) (Real.exp (-3 * γ * P)) C l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Root design: the finite dimensional model
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

public section

open SmoothBranching.Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}

/-- Trace read off the spectrum. -/
@[expose] noncomputable def eigTrace [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : ℝ :=
  ((eig A).map Complex.re).sum

/-- A hyperbolic model on the blowup, with no roots at infinity. -/
structure RootDesign [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (Q : E →L[ℝ] E →L[ℝ] E) (k : ι → ℕ) (y : ι → E) : Prop where
  symm (v w : E) : Q v w = Q w v
  quad {v : E} : Q v v = 0 → v = 0
  inj : Function.Injective y
  roots (v : E) : A v + Q v v = 0 ↔ ∃ i, v = y i
  index (i : ι) : FlowIndex (k i) (A + (2 : ℝ) • Q (y i))
  signature : Function.Injective (fun i => eigTrace (A + (2 : ℝ) • Q (y i)))

/-- The leading secant expansion in period-map variables near the origin. -/
structure RootExpansion (A : E →L[ℝ] E) (Q : E →L[ℝ] E →L[ℝ] E)
    (σ : Hy ℝ) (F : Hy (E → E)) : Prop where
  small : σ ≺₀ 1
  zero : Ev (F 0 = 0)
  secant {x y : Hy E} (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) :
    ‖F x - F y - σ • A (x - y) - Q x x + Q y y‖ ≺₀ (σ + ‖x‖ + ‖y‖) * ‖x - y‖

/-- Roots on the germ, with asymptotics. -/
structure RootBranches (σ : Hy ℝ) (F : Hy (E → E))
    (y : ι → E) (x : Hy (ι → E)) : Prop where
  small (i : ι) : ‖x i‖ ≺₀ 1
  scale (i : ι) : ‖x i - σ • y i‖ ≺₀ σ
  root (i : ι) : Ev (F (x i) = 0)
  inj : Ev (Function.Injective x)
  zero {i : ι} : y i = 0 → Ev (x i = 0)
  all {z : Hy E} : ‖z‖ ≺₀ 1 → Ev (F z = 0) → ∃ i, Ev (z = x i)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization

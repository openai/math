module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Conformal change formulas

Definitions (Hessian, Schouten, Weyl) and interface (`ConformalAPI`).
Use e.g. `hg.conformal_schouten hh hu hne he` with scale convention
`he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y`, i.e. `h` is the rescaling
by `u^{-2}`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology Matrix

variable {n : ℕ}

/-- Kulkarni–Nomizu product. If `g` is a metric, `(1/2) • kulkarni g g`
is the curvature tensor for constant sectional curvature +1. -/
def kulkarni (g p : Mat n n) : T4 n :=
  fun i j k l => g i k * p j l + p i k * g j l - g i l * p j k - p i l * g j k

namespace Coord

/-- Hessian of a scalar field (covariant). -/
def hessian (g : V n → Mat n n) (u : V n → ℝ) (x : V n) : Mat n n :=
  Matrix.of fun i j => pd i (pd j u) x - ∑ a, christ g x a i j * pd a u x

/-- Gradient of a scalar field. -/
def gradUp (g : V n → Mat n n) (u : V n → ℝ) (x : V n) : V n :=
  (g x)⁻¹ *ᵥ fun j => pd j u x

section
variable (g : V 4 → Mat 4 4) (x : V 4)
/-- Schouten tensor (dimension four). -/
def schouten : Mat 4 4 :=
  (1 / 2 : ℝ) • (ricci g x - (scalar g x / 6) • g x)

/-- Weyl tensor (indices down, dimension four). -/
def weyl : T4 4 :=
  riemann g x - kulkarni (g x) (schouten g x)
end

end Coord

namespace Mfd

/-- Hessian of a scalar field (covariant). -/
def hessian (M : Mfd n) (g : M → Mat n n) (u : M → ℝ) (x : M) : Mat n n :=
  Coord.hessian (M.inChart g (M.chart x)) (u ∘ (M.chart x).symm) (M.chart x x)

/-- Gradient of a scalar field. -/
def gradUp (M : Mfd n) (g : M → Mat n n) (u : M → ℝ) (x : M) : V n :=
  Coord.gradUp (M.inChart g (M.chart x)) (u ∘ (M.chart x).symm) (M.chart x x)

section
variable (M : Mfd 4) (g : M → Mat 4 4) (x : M)

/-- Schouten tensor (dimension four). -/
def schouten : Mat 4 4 :=
  Coord.schouten (M.inChart g (M.chart x)) (M.chart x x)

/-- Weyl tensor (indices down, dimension four). -/
def weyl : T4 4 :=
  Coord.weyl (M.inChart g (M.chart x)) (M.chart x x)
end

end Mfd

open Coord

class ConformalAPI : Prop where
  conformal_christApply {n : ℕ} {g h : V n → Mat n n} {u : V n → ℝ} {x : V n}
    (hg : IsMetricAt 1 g x) (hh : IsMetricAt 1 h x) (hu : ContDiffAt ℝ 1 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) (v w : V n) :
    u x • (christApply g x v w - christApply h x v w) =
      fderiv ℝ u x v • w + fderiv ℝ u x w • v - bil (g x) v w • gradUp g u x
  conformal_christ {n : ℕ} {g h : V n → Mat n n} {u : V n → ℝ} {x : V n}
    (hg : IsMetricAt 1 g x) (hh : IsMetricAt 1 h x) (hu : ContDiffAt ℝ 1 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) (i j k : Fin n) :
    u x * (christ g x i j k - christ h x i j k) =
      pd j u x * (if i = k then 1 else 0) + pd k u x * (if i = j then 1 else 0) -
        g x j k * gradUp g u x i
  conformal_schouten {g h : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4}
    (hg : IsMetricAt 2 g x) (hh : IsMetricAt 2 h x) (hu : ContDiffAt ℝ 2 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) :
    (2 * u x ^ 2) • (schouten h x - schouten g x) =
      (2 * u x) • hessian g u x - (∑ i, pd i u x * gradUp g u x i) • g x
  conformal_weyl {g h : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4}
    (hg : IsMetricAt 2 g x) (hh : IsMetricAt 2 h x) (hu : ContDiffAt ℝ 2 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) :
    weyl g x = u x ^ 2 • weyl h x

namespace Coord.IsMetricAt
export ConformalAPI (conformal_christApply conformal_christ conformal_schouten conformal_weyl)
end Coord.IsMetricAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

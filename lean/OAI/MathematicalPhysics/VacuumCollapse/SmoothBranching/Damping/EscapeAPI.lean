module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs

/-!
# Escape functions

Interface for SB Me5, Mq2.1. We take logs: `f (x,k)` will scale like
`log (rad x * rad k)`. Use the physical quadratic Hamiltonian, so
future frequencies in the inequalities raise to the **future**.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open Cyl Set
open scoped Matrix ContDiff

def H (g : Fabric) (z : V 4 × V 4) : V 4 × V 4 :=
  ((2 : ℝ) • ((met g z.1)⁻¹ *ᵥ z.2), - SmoothBranching.grad (fun x => bil (met g x)⁻¹ z.2 z.2) z.1)

def D (g : Fabric) (a : V 4 → ℝ) (z : V 4 × V 4) : ℝ :=
  fderiv ℝ a z.1 (H g z).1 + 2 * a z.1 * fderiv ℝ ell z.1 (H g z).1

structure Escape (g : Fabric) (p : ℕ) (ν : ℝ)
    (a : V 4 → ℝ) (f : V 4 × V 4 → ℝ) : Prop where
  cd_a : ∀ x ∈ X, ContDiffAt ℝ 1 a x
  cd_f : ∀ z ∈ X ×ˢ X, ContDiffAt ℝ 1 f z
  echo_a : Echo p a
  echo_f {x k : V 4} : x ≠ 0 → k ≠ 0 → f (dy p x, dy (- (p : ℤ)) k) = f (x,k)
  homo {x k : V 4} {t : ℝ} :
    x ≠ 0 → k ≠ 0 → t ≠ 0 → f (x, t • k) = Real.log |t| + f (x,k)
  strict {x k : V 4} :
    x ≠ 0 → bil (met g x)⁻¹ k k = 0 → 0 < ((met g x)⁻¹ *ᵥ k) 0 →
      0 < D g a (x,k) ∧ 2 * |a x| * |fderiv ℝ f (x,k) (H g (x,k))| < ν * D g a (x,k)

structure Universal (a : V 4 → ℝ) : Prop where
  smooth : ∀ x ∈ X, ContDiffAt ℝ ∞ a x
  scale (x : V 4) {t : ℝ} : 0 < t → a (t • x) = a x
  exists_escape {g : Fabric} {ν : ℝ} {p : ℕ} :
    Ma ν g → 0 < p → Echo p g → (∀ x ∈ X, ContDiffAt ℝ 2 g x) →
    ∃ f, Escape g p ν a f ∧
      ∀ m : ℕ, (∀ x ∈ X, ContDiffAt ℝ (m+1) g x) →
        ∀ z ∈ X ×ˢ X, ContDiffAt ℝ m f z
  exists_escape_cavity {g : Fabric} {ν : ℝ} {p : ℕ} {Y : V 4 → V 4} :
    Ma ν g → 0 < p → Echo p g → (∀ x ∈ X, ContDiffAt ℝ 2 g x) →
    Rig.Clock 1 p (met g) Y → (∀ ε > 0, ∃ r > 0, Rig.Short ε r (met g)) →
    ∃ f, Escape g p ν a f ∧
      (∀ m : ℕ, (∀ x ∈ X, ContDiffAt ℝ (m+1) g x) →
        (∀ x ∈ X, ContDiffAt ℝ m Y x) → ∀ z ∈ X ×ˢ X, ContDiffAt ℝ m f z) ∧
      ∃ δ > 0, ∀ x ∈ Rig.cavity δ, ∀ k ∈ X,
        |bil (met g x)⁻¹ k k| ≤ δ * rad k ^ 2 →
          f (x,k) = Real.log |k ⬝ᵥ Y x|

def alpha : V 4 → ℝ :=
  Classical.epsilon Universal

class EscapeAPI : Prop where
  alpha_universal : Universal alpha
  ma_of_escape {g : Fabric} {p : ℕ} {ν : ℝ} {a f} :
    Escape g p ν a f →
    Base g → 0 < p → Echo p g → (∀ x ∈ X, ContDiffAt ℝ 2 g x) → Ma ν g

export EscapeAPI (alpha_universal ma_of_escape)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

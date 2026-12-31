module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinMoreDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Linear Kerr model in AP gauge

For constant lapse one. Schwarzschild plus the term linear in angular momentum.
Our vector parameter `a` is minus three times angular momentum; the physical Kerr
parameter is therefore `-(3m)⁻¹ • a` when mass `m` is nonzero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate
open Complex (I)

/-- Algebraic expressions for the model. `κ` is `axial a u` and `h` its eth derivative. -/
def modelAt (m w : ℝ) (κ h : ℂ) : State :=
  let w := (w : ℂ)
  let m := (m : ℂ)
  .mk
    (quad (w ^ 2 * m / 2 + w ^ 3 * h / 3) 0 (w ^ 2 * κ / 2) 0)
    (quad (w ^ 3 * κ / 3) (-1) 0 0)
    (quad (-(w ^ 3 * (1 + m * w) * conj κ / 6)) 0 (1 / 2 - m * w - w ^ 2 * h / 2) 0)
    (quad (w ^ 2 * κ / 2) 0 0 0)
    (quad (1 / 2 - 2 * m * w) (-w * conj κ) (-w * κ) 0)
    ![0, w ^ 2 / 2 * (1 + m * w) * conj κ, m + w * h, κ, 0]

/-- Model; exact Schwarzschild for `a = 0`. -/
def model (m : ℝ) (a : V 3) (p : Pt) : State :=
  modelAt m p.w (axial a p.u) (I * ↑(a ⬝ᵥ n p.u))

section algebra
open scoped CR

attribute [local irreducible] n axial

variable (m : ℝ) (a : V 3) (p : Pt)
local notation "κ" => axial a p.u
local notation "w" => (p.w : ℂ)

theorem model_z : (model m a p).z p.w = quad (w ^ 3 * κ / 6) 1 0 0 := by
  apring

theorem model_x :
    (model m a p).x p.w =
      quad (w ^ 2 * (1 / 2 - m * w)) (-(w ^ 3 * conj κ / 2)) (-(w ^ 3 * κ / 2)) 1 := by
  apring

theorem model_det : (model m a p).det p.w = 1 := by
  apring

theorem good_model : (model m a p).Good p.w 1 := ⟨one_pos, (model_det m a p).symm ▸ one_pos⟩

end algebra

open scoped ContDiff

/-- Regularity and equivariance of the linear Kerr model. -/
class ModelTheory : Prop where
  smooth (m : ℝ) (a : V 3) (p : Pt) : p.u ≠ 0 →
    ContDiffAt ℝ ∞ (fun x : ℝ × V 3 × Pt => model x.1 x.2.1 x.2.2) (m, a, p)
  equiv (m : ℝ) (a : V 3) : IsEquiv (model m a)

namespace ModelTheory
variable [ModelTheory]

lemma cd (m : ℝ) (a : V 3) (p : Pt) (hp : p.u ≠ 0) :
    ContDiffAt ℝ ∞ (model m a) p :=
  (smooth m a p hp).comp p (f := fun q => (m, a, q))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma diff (m : ℝ) (a : V 3) (p : Pt) (hp : p.u ≠ 0) :
    DifferentiableAt ℝ (model m a) p :=
  (cd m a p hp).differentiableAt (by decide)

end ModelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

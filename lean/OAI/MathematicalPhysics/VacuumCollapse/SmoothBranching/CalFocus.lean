module

public import Mathlib.Basic.Real.Basic

/-!
# Lens prescriptions

The through-cut link mismatch jets of Cc3.3 and Vb3 are prescribed
in the form `Focus.poly`. No broadcast term. We use a sum of powers,
rather than a radial leading part; it similarly has positive Hessian
off zero for even `D ≥ 2`, and the large-D limit confines to a square.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

/-- Jet parameters, with all h powers already included. -/
structure Focus where
  D : ℕ
  m : ℕ
  /-- Constant delay. -/
  shift : ℝ := 0
  /-- Relative change in slope; total slope is `1 + dil`. -/
  dil : ℝ := 0
  /-- Nonnegative defocusing. -/
  defocus : ℝ := 0
  /-- Linear tilt control. -/
  lin : ℝ := 0
  /-- Quadratic tilt control. -/
  quad : ℝ := 0
  deriving Inhabited

def focusBase {𝕜 : Type*} [Field 𝕜] (D : ℕ) (y : Fin 2 → 𝕜) : 𝕜 :=
  y 0 ^ D + y 1 ^ D + ((y 0 + y 1)/2) ^ D + ((y 0 - y 1)/2) ^ D

def rad2 {𝕜 : Type*} [CommSemiring 𝕜] (y : Fin 2 → 𝕜) : 𝕜 :=
  y 0 ^ 2 + y 1 ^ 2

/-- Mismatch (arriving label minus outgoing). -/
def Focus.poly (f : Focus) (p : Fin 3 → ℝ) : ℝ :=
  let u := p 0
  let y := fun i => p (Fin.succ i)
  focusBase f.D y + ((u ^ (2*f.m) + f.defocus + f.quad) * rad2 y + f.lin * y 0)
    + (f.shift + f.dil*u)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

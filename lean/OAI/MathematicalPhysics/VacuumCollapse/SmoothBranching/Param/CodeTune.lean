module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Layout

/-!
# Circuit and timing parameters

Fixed globally; for use both in pure layout estimates and annual computations.
See Cc2, Cc3, Cc5, Cg, Vb.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param

set_option autoImplicit false
noncomputable section

open Ultra Code

/-- Cp truncations (dither order, Taylor order, number of resets). -/
@[upar_def] def cpOrder : Hy ℕ := giant 1220

@[upar_def] def stampOrder : Hy ℕ := giant 1221

/-- Length of each logic-terminal final mask train, independent of aperture. -/
@[upar_def] def nLogic : Hy ℕ := giant 1230

/-- D₀ in Cg, bounding reading distance from the sensor. -/
@[upar_def] def D0 : Hy ℕ := giant 1235

@[upar_def] def nF : Hy ℕ := 10 * S

@[upar_def] def nE : Hy ℕ := giant 2000 / (2 * mE) + 1

/-- Groups per macro. Each group has m stacks. -/
@[upar_def] def groups : Hy ℕ := giant 1380

/-- 6r atoms per stack. One atom = one bridge slip. -/
@[upar_def] def r : Hy ℕ := 2 * giant 1120 * (giant 2000 / (9 * m)) + 1

/-- Duration of one atom is t L + O(1). -/
@[upar_def] def t : Hy ℝ := w * Splan / (6 * (r : ℝ))

@[upar_def] def gapAtoms : Hy ℕ := 6 * r * (5 * m)

@[upar_def] def ampLen : Hy ℕ := 6 * r * (2 * m)

@[upar_def] def volts : Hy Levels := ⟨a, aW, aG⟩

@[upar_def] def apM : Hy (Aperture → ℕ) := fun
  | .W => mW
  | .I => mI
  | .R => mR
  | .S => mS
  | .F => mF
  | .E => mE

@[upar_def] def apσ : Hy (Aperture → ℝ) := fun
  | .W => σW
  | .I => σI
  | .R => σR
  | .S => σS
  | .F => σF
  | .E => σE

/-- Lift-cutoff exponent σ_c for given logic-terminal aperture. -/
@[upar_def] def liftσ : Hy (Aperture → ℝ) := fun
  | .I => (σW + σI) / 2
  | _  => (σI + σR) / 2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param

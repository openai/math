module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm

/-!
# Raw transport operators in exterior variables

The acceleration and transport increments that we use to advance
an expansion. All input/output functions are in Cartesian coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Control Control.Optic Stab.Laser Stab.Laser.GlobalK
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (s : Site)

/-- Mean equation increment, allowing changes of command and tape. -/
def Lin (g : Fabric) (β : Cmd) (j : Fabric) (x : V 4) : Ten ℝ :=
  s.mint.baseLin g β (-j) x

/-- Transport acting on phase. -/
def D (p : PhaseFn) (x : V 4) : ℝ :=
  project (fun c y =>
    -((s.mint.localOp c y).vec (grad (s.carrier ∘ putAt c) y) ⬝ᵥ grad (p ∘ putAt c) y)) x

/-- Slow-metric contribution to the eikonal. -/
def drift (g : Fabric) (x : V 4) : ℝ :=
  project (fun c y =>
    symb (fderiv ℝ Bank.qform.a (s.mint.par c y, 0) (0, g x))
      (grad (s.carrier ∘ putAt c) y)) x

/-- Amplitude transport. -/
def transport (u : Fabric) (x : V 4) : Ten ℝ :=
  project (fun c y =>
    (s.mint.localOp c y).transport (jCov (s.carrier ∘ putAt c) y) (j1 (u ∘ putAt c) y)) x

/-- Transport on the angle derivative. -/
def W (v : WaveFn) (z : V 4 × ℝ) : Ten ℝ :=
  s.transport (fun x => dTheta v (x, z.2)) z.1

/-- Contribution to the mean equation, at two successive orders of the linear
history: a shifted amplitude, then its product with the leading amplitude. -/
def crossAvg (u v : WaveFn) (x : V 4) : Ten ℝ :=
  circleMean fun θ => project (fun c y =>
    Bank.qform.cross (s.mint.par c y, 0) (grad (s.carrier ∘ putAt c) y)
      (jFast (fun z => u (putAt c z.1, z.2)) (y, θ))
      (jFast (fun z => v (putAt c z.1, z.2)) (y, θ))) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

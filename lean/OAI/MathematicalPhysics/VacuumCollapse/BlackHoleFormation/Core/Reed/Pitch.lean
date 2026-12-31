module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.SphereCap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereMessages

/-! # Pitched caps

For steady stations we can request exact jets of the optical data at a
trial round graph near radius 0.17, in angular coordinates at each
pole, during the last bit of the homotopy (`s` near one). These data:
zero-speed osculation, angular velocity and toll rate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed

set_option autoImplicit false
noncomputable section
@[expose] public section
open SmoothBranching

open SmoothBranching.Bichar Toll
open scoped ContDiff Matrix.Norms.Elementwise

variable {j : ℕ}

/-- Trial radius in the stretched station. A function of apparatus
scale C, stage coefficient c and homotopy parameter s. -/
def trial (C c s : ℝ) := 0.17 - (1-s) / √c / C

/-- Test jets in each cap chart. The wind at zero message points up
the sphere but with a very flat zero at either pole. Both toll and
wind are for **decreasing** E time. -/
def Pitch (d n : ℕ) (R c s μ : ℝ) (u : Message j) (g : Met) : Prop :=
  ∀ p, EqJet j (Toll.readCap g 0 R p) (fun y =>
    (0, μ * (s * rad y ^ (2*n) + 2*(1-s)*√c) + Taylor.unpack (u p).1 y,
      (-μ * s * mark p * rad y ^ d) • y + Taylor.unpack (u p).2 y)) 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed

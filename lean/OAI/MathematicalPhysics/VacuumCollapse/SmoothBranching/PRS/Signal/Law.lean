module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky

/-!
# Reading and sending on rays

Core coefficients for the relay kernel of PRS III.D and WKB. With outward chamber metric
`g`, past-raising covector convention, `receive` contracts variations of `encode g` in the
Hamiltonian ray reading. `send` describes acceleration per unit emission density, paired with
tests using coordinate time measure on the ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Bichar EAlg Stab.Port

def receive (g : Met) (z : Sky) : Ten ℝ :=
  let u := Reduced.encode (g z.1);
  -(Real.exp (2 * Reduced.size u) • ((Reduced.lift u)ᵀ *ᵥ z.src g))

def send (g : Met) (t₀ : ℝ) (z : Sky) : Ten ℝ :=
  (Real.exp (2 * (t₀ - z.t)) / (Real.sqrt |(g z.1).det| * |z.nullVec g 0|)) •
    Reduced.emit (Reduced.encode (g z.1)) (z.cov g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

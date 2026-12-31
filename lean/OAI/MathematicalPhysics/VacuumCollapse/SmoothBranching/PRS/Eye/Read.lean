module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Angular response reading

At the two constant-radius similarity horizons of a spherical paired station,
in shrinking-chamber coordinates in each side. A linearized metric controls the
displacement and drift of each null sheet. See PRS I.E (here no high harmonics;
we aim simply at a multiple of a first-harmonic gradient in each angular field).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

/-- Gradient on the round sphere. -/
def grad (f : V 3 → ℝ) (θ : V 3) : V 3 :=
  fun j => fderiv ℝ (fun x => f (dir x)) θ (Pi.single j 1)

/-- Height-gradient target (on the unit sphere). -/
def aim (θ : V 3) : V 3 := Pi.single 0 1 - θ 0 • θ

def pt (r : ℝ) (θ : V 3) : V 4 := tx 0 (r • θ)

/-- On the background horizon, this equals the multiple
converting the round angular metric to the chamber one. -/
def scale (g : Fabric) (b : Bool) (θ : V 3) : ℝ :=
  -(sp (gi (face b g) (pt 0.1 θ) 0) ⬝ᵥ θ)

def slope (g : Fabric) (b : Bool) (θ : V 3) : ℝ :=
  deriv (fun r => gi (face b g) (pt r θ) 0 0) 0.1

/-- Radial displacement variation read off from null tangency. -/
def displacement (g h : Fabric) (b : Bool) (θ : V 3) : ℝ :=
  -gi (face b h) (pt 0.1 θ) 0 0 / slope g b θ

/-- Mixed time-angular perturbation with angular index raised. -/
def drag (g h : Fabric) (b : Bool) (θ : V 3) : V 3 :=
  let v := sp (gi (face b h) (pt 0.1 θ) 0)
  (0.1 / scale g b θ) • (v - (v ⬝ᵥ θ) • θ)

/-- Angular wind variation. -/
def read (g h : Fabric) (b : Bool) (θ : V 3) : V 3 :=
  grad (displacement g h b) θ - drag g h b θ

/-- Sufficient tolerance for north–south. -/
def GoodRead (g h : Fabric) : Prop :=
  ∀ b θ, rad θ = 1 →
    jnorm 1 (fun x => read g h b (dir x) - aim (dir x)) θ < 0.0001

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

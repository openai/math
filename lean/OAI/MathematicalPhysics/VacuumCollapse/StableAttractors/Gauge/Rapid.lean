module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Rapid decay

Definition only; for Fourier estimates (and an anisotropic version) see
`Sob.Fourier.Gauge`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open Torus

/-- Internal Schwartz estimates (all standard derivative and decay orders). -/
def Rapid (G : Gauge) {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ (X d → F)) (sz : ℋ ℝ) : Prop :=
  ∀ (x : ℋ (X d)) (n : ℕ), G.Sym ⊤ f x (fun _ => 1) (sz * (br x ^ n)⁻¹)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

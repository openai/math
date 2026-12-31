module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Polarized Hessians (Stock.3)

Near a point off the focus nodes each possibly active fast packet has
a single phase. The metric Hessian is asymptotic to its background value
plus `n ⊗ n ⊗ D` where n is the phase gradient and D a symmetric matrix;
D needn't be bounded. We record also a small potential B integrating D
in the phase, thus ∂ᵢB ≈ nᵢ D. For the ray comparison we'll use this
only in a region where we have the polarization cancellations from
the constraint; we keep that condition separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Filter Topology

structure Osc where
  n : X 4 → X 4
  D : X 4 → Mat 4
  B : X 4 → Mat 4
  /-- Small positive regulator (for `Stock.Bend`), e.g. inverse frequency. -/
  δ : ℝ

namespace Osc

structure Good (o : ℋ Osc) (x : ℋ (X 4)) : Prop where
  pos : Ev (0 < o.δ)
  symm : Ev ((o.D x).Symm)
  small : Cv (o.δ * ‖o.D x‖) 0
  reg : Ev (DifferentiableAt ℝ o.n x ∧ DifferentiableAt ℝ o.B x ∨
    (o.B =ᶠ[𝓝 x] 0 ∧ o.D x = 0))
  amp : Cv ((‖o.n x‖ + ‖jac o.n x‖) * ‖o.B x‖) 0
  slope (i : Fin 4) : Cv (‖o.n x‖ * ‖pd i o.B x - o.n x i • o.D x‖) 0

structure Models (o : ℋ Osc) (g : ℋ GField) (x : ℋ (X 4))
    (g₀ : GField) (x₀ : X 4) : Prop where
  good : Good o x
  hess (i j : Fin 4) :
    Cv (pds [i, j] g x - (o.n x i * o.n x j) • o.D x) (pds [i, j] g₀ x₀)

end Osc

/-- Validity throughout a fixed neighborhood of p. -/
def Packets (g : ℋ GField) (d : ℋ (Set (X 4))) (g₀ : GField) (p : X 4) : Prop :=
  ∃ o : ℋ Osc, ∀ᶠ y in 𝓝 p, ∀ x : ℋ (X 4), Cv x y → Ev (x ∈ d) → Osc.Models o g x g₀ y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

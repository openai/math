module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Sampling

/-!
# Stochastic input to the clock inversion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology

/-- Interval spectrum for average costs as functions of the disk label;
and for absolutely continuous sampling an almost sure invariance principle
around drift `c`. -/
structure CostLaw (c τ : ℝ) (P : Profile) (D : Set Plane) (B : Plane → ℕ → ℝ) : Prop where
  good : P.Good c
  spectrum : P.Spectrum D (fun y => acc (fun n => B y n / n))
  asip : UnderArea D fun y w =>
    Tendsto (fun n : ℕ => (B y n - (c * n + τ * w.val n)) / √n)
      atTop (𝓝 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerBall

/-!
# Plots in abstract power balls

Same definition as for `K.Plot`; this generality simplifies e.g. Picard arguments
and the calculus of operators on fields. `ball`/`normed` bridge between the two for
the canonical ball. Keeping a separate `K.Plot` (with dot API and automation)
lets users work directly with `K.Bd` in the most common case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace PowerBall
open scoped Est

variable {K : Scale} {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
variable (B : PowerBall K A) (m : PlotKind)

/-- A curve polynomial through every accuracy. -/
@[estimate f]
structure Plot (f : ℋ (ℝ → A)) : Prop where
  bound : ∃ b : ℝ, ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t)
  approx (b : ℝ) : ∃ S : Finset ℤ, (∀ j ∈ S, m.adm j) ∧ ∃ c : ℋ (ℤ → A),
    ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - ∑ j ∈ S, m.mono j t • c j)

/-- When the module balls respect coefficient extraction. -/
def HandlesPCoeff : Prop :=
  ∀ (m : PlotKind) (b : ℝ) (f : ℋ (ℝ → A)),
    (∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t)) →
    ∀ j : ℤ, B.Bd b (K.pcoeff m f j)

end PowerBall

variable {K : Scale} {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]
  [∀ [Cur], NormedSpace ℝ E] {m : PlotKind} {f : ℋ (ℝ → E)}

theorem Scale.Plot.ball (h : K.Plot m f) : (K.ball E).Plot m f :=
  ⟨h.bound, h.approx⟩

theorem PowerBall.Plot.normed (h : (K.ball E).Plot m f) : K.Plot m f :=
  ⟨h.bound, h.approx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

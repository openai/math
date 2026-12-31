module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.SkyCut

/-!
# AF seed in station variables

Alongside `Leg.HasCut` we want to recognize the *very same initial data*,
up to change of units and relabeling, in an asymptotically flat launch.
This comparison pertains to the data, without any requirement that chosen
completions/continuations coincide.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg

set_option autoImplicit false

@[expose] public section

open scoped ContDiff

/-- The station launch data `d` are the leg's initial data in station
variables. `γ` goes from station to seed spatial labels; at the static
end its inverse is simply a dilation by the length factor. -/
def Transposes (l : Leg) (d : Data) : Prop :=
  ∃ (m : ℝ) (γ : V 3 ≃ₜ V 3), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ γ.symm ∧
    (∀ x, l.seed.R ≤ rad x → γ.symm x = m • x) ∧
    (l.seed.d.scale m).pullback γ = d ∧ 0 < m

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg

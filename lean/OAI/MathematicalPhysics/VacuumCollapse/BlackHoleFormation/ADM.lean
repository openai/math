module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Recording ADM four-momentum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section

open SmoothBranching
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-- All-orders AF decay of data in asymptotic coordinates. -/
def Asymp (d : Data) : Prop :=
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (1 + j) * ‖iteratedFDeriv ℝ j (fun y => d.h y - 1) x‖ ≤ C ∧
    rad x ^ (2 + j) * ‖iteratedFDeriv ℝ j d.k x‖ ≤ C

/-- An end chart: a smooth diffeomorphism of a radial exterior
onto a complement of a compactum, preserving infinity. -/
structure EndChart (F : OpenPartialHomeomorph (V 3) (V 3)) : Prop where
  source : ∃ r > (0 : ℝ), F.source = {x | r < rad x}
  compact : IsCompact F.targetᶜ
  smooth : ContDiffOn ℝ ∞ F F.source
  smooth_symm : ContDiffOn ℝ ∞ F.symm F.target
  tendsto : Filter.Tendsto F (Filter.cocompact _) (Filter.cocompact _)
  tendsto_symm : Filter.Tendsto F.symm (Filter.cocompact _) (Filter.cocompact _)

/-- Existence of a smooth AF Cauchy slice with ADM four-momentum `p` in an end chart.
If `zeroTT`, we ask also for fine AF decay (leading Schwarzschild,
no leading TT term; mass `p 0`) in the same marking. Not asserting uniqueness
across slices/charts. -/
def HasADM {M : Mfd 4} (g : Lor M) (R : Set M) (p : V 4) (zeroTT : Prop := False) : Prop :=
  ∃ σ, g.MG R σ ∧ ∃ F, EndChart F ∧
    let d := g.data (σ ∘ F)
    Asymp d ∧ d.HasADM p ∧ (zeroTT → d.Fine (p 0))

lemma HasADM.mono {M : Mfd 4} {g : Lor M} {R : Set M} {p : V 4} {fine weaker : Prop}
    (h : HasADM g R p fine) (h' : weaker → fine) : HasADM g R p weaker :=
  let ⟨σ, hσ, F, hF, hs, ha, hf⟩ := h
  ⟨σ, hσ, F, hF, hs, ha, fun hw => hf (h' hw)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Collection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile

/-!
# Recurrent rays at a tangent station

To prepare the station geometric verifications for both the finite-order
and the smooth estimates of the auxiliary PDE, we show collection in the
whole closed pre region at a tangent station, with only two possible
limiting orbits, and identify the frequency rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

@[expose] public section

noncomputable section

open World
open scoped Matrix.Norms.Elementwise

def rays (s : Scene) : Set ((ℝ → V 4) × ℝ) :=
  {(s.pinPt, 0), (s.sinkPt, s.χ)}

/-- Recurrence and pin geometry. -/
class RecurrenceAPI : Prop where
  /-- Any causal trajectory trapped in this closed pre region
  approaches one of the two poles in the future. -/
  collects {s : Scene} {k : ℕ} {inner : ℝ} (h : s.Valid k inner) :
    Gate.Auxiliary.Collects s.g {p | inner ≤ rad (sp p) ∧ s.Γ.gap p ≤ 0} s.rays

  /-- Pole orbits lift to null bicharacteristics with these defect rates.
  Gate uses contravariant metric for Hamilton's equations. -/
  hamilton {s : Scene} {k : ℕ} (h : s.Local k) :
    ∀ γ χ, (γ, χ) ∈ s.rays → ∃ ξ,
      Gate.Hamilton s.P (fun p => (s.g p)⁻¹) (grad (fun p => (s.g p)⁻¹)) γ ξ (-χ)

namespace Valid
export RecurrenceAPI (collects)
end Valid

namespace Local
export RecurrenceAPI (hamilton)
end Local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

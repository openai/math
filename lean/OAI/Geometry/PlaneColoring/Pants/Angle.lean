module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-- An angle has a continuous real lift (in turns) on the indicated set. -/
def RealLift (g : ℂ → UnitAddCircle) (s : Set ℂ) : Prop :=
  ∃ f : ℂ → ℝ, ContinuousOn f s ∧ ∀ x ∈ s, (f x : UnitAddCircle) = g x

/-- Half-angle cover, used as a connectedness certificate of odd winding, even
for non locally connected compact sets on which loops may not be available. -/
def halfCover (g : ℂ → UnitAddCircle) (s : Set ℂ) : Set (ℂ × UnitAddCircle) :=
  {p | p.1 ∈ s ∧ p.2 + p.2 = g p.1}

lemma RealLift.mono {g : ℂ → UnitAddCircle} {s t : Set ℂ}
    (h : RealLift g t) (hst : s ⊆ t) : RealLift g s := by
  obtain ⟨f, hc, he⟩ := h
  exact ⟨f, hc.mono hst, fun x hx => he x (hst hx)⟩

end OAI.Geometry.PlaneColoring.Pants

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCoarse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion

/-!
# One-step course licensing

Coarse path relation at a step of ERun. In addition to station flights, we allow
two kinds of course changes. "Turns" follow ideal bends in the high band.
"Broad" events have looser constraints, not tied to any bend fan; they occur
only in lower bands and are charged to a count of special steps (spills).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false
@[expose] public section
noncomputable section

open Scan

def Broad (ls : Set Ruling) (G : ℝ → ℝ) (ε : ℝ) (x y : Node) : Prop :=
  ∃ l ∈ ls, ∃ t ∈ l.times,
    dist x.pt (l.pt t) ≤ ε ∧
    dist y.pt (l.pt t) ≤ ε ∧
    ∀ ζ ∈ Set.Ioc 0 1, ζ ≤ dist x.dir (l.dir t) →
      (G ζ)⁻¹ ≤ dist y.dir (l.dir t) ∧
      y.freq ≤ G ζ * x.freq ∧ x.freq ≤ G ζ * y.freq

def StepReach [Epoch] [Cur] (s : Scene) (ls : Set Ruling) (G : ℝ → ℝ) (ε : ℝ)
    (special : Prop) (x y : Node) : Prop :=
  Glide s ε x y ∨
    ∃ u v, Glide s ε x u ∧ Glide s ε v y ∧
      ((∃ b, Turn s ε b u v ∧ Ep.H.val ^ (1.0558 : ℝ) ≤ u.freq) ∨
        (special ∧ u.freq ≤ Ep.H.val ^ (0.99 : ℝ) ∧ Broad ls G ε u v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

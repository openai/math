module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Raw spatial jets for wave fields

We give a pointwise recovery principle for spacetime derivatives from
spatial ones. These definitions phrase the input regularity. See
`Raw.Equations`, `Raw.Splice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Field and time derivative on a slice. -/
def pair (h : X 4 → E) (t : ℝ) (z : X 3) : E × E :=
  (h (X.cons t z), pd 0 h (X.cons t z))

/-- Spatial bounds on the pair. -/
def Spatial (G : Gauge) (k : ℕ∞) (h : ℋ (X 4 → E))
    (x : ℋ (X 4)) (L w : ℋ ℝ) : Prop :=
  G.Sym k (pair h (x 0)) (X.tail x) (fun _ => L) w

/-- Crude spatial bounds on a neighborhood, used to deduce qualitative
spacetime regularity from the equation. -/
def Locally (G : Gauge) (k : ℕ∞) (h : ℋ (X 4 → E)) (x : ℋ (X 4)) : Prop :=
  ∃ U : ℋ (Set (X 4)), Ev (U ∈ 𝓝 x) ∧ ∃ L w : ℋ ℝ,
    ∀ y : ℋ (X 4), Ev (y ∈ U) → Spatial G k h y L w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

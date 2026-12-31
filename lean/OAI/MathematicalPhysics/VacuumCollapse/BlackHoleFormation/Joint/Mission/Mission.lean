module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# A marked spacetime and its dependence on open data

Terminology: `after` includes the slice itself. `shadow` on the data slice uses both
time directions and returns a set of labels (the coordinates under the marking).
`domain E` is where the shadow lies within E. Thus it is the spacelike complement
of the complementary data.

Two maximal developments agreeing in an open connected data region have an
isometric identification of these domains. See `Mission.Link`, `Mission.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

structure Mission extends Region where
  σ : V 3 → M

namespace Mission
variable (X Y : Mission)

abbrev Valid := X.g.MG X.U X.σ

def slice := range X.σ

def data := X.g.data X.σ

def after := X.g.future X.U X.slice

def before := X.g.past X.U X.slice

def shadow (x : X.M) : Set (V 3) :=
  {p | X.g.Causal X.U (X.σ p) x ∨ X.g.Causal X.U x (X.σ p)}

def domain (E : Set (V 3)) : Set X.M :=
  {x ∈ X.U | X.shadow x ⊆ E}

/-- Canonical isometry over a common data region, one direction. -/
structure Link (E : Set (V 3)) (f : X.M → Y.M) : Prop where
  iso : X.g.IsoEmb Y.g ∞ (X.domain E) (Y.domain E) f
  marking (p) : p ∈ E → f (X.σ p) = Y.σ p
  shadow {x} : x ∈ X.domain E → Y.shadow (f x) = X.shadow x
  after {x} : x ∈ X.domain E → (f x ∈ Y.after ↔ x ∈ X.after)
  before {x} : x ∈ X.domain E → (f x ∈ Y.before ↔ x ∈ X.before)
  causal {x z} : x ∈ X.domain E → z ∈ X.domain E →
    (Y.g.Causal Y.U (f x) (f z) ↔ X.g.Causal X.U x z)
  chron {x z} : x ∈ X.domain E → z ∈ X.domain E →
    (Y.g.Chron Y.U (f x) (f z) ↔ X.g.Chron X.U x z)

/-- Both directions of the isometry. -/
structure Links (E : Set (V 3)) (f : X.M → Y.M) (g : Y.M → X.M) : Prop where
  left : X.Link Y E f
  right : Y.Link X E g
  inverse : InvOn g f (X.domain E) (Y.domain E)

class API : Prop where
  links {X Y : Mission} : X.Valid → Y.Valid → ∀ {E : Set (V 3)},
    IsOpen E → IsConnected E → EqOn X.data Y.data E →
    ∃ f g, X.Links Y E f g

variable {X Y}

lemma Links.symm {E f g} (h : X.Links Y E f g) : Y.Links X E g f :=
  ⟨h.right, h.left, h.inverse.symm⟩

end Mission

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

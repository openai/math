module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Bands

/-!
# From a strip to an expensive slice

A finite family of disjoint angular bands runs from hot marked points
to spatial infinity along the original slice (in the tail). With enough
bands at controlled projection scale, these guarantee `Prospects` for
the desired enclosure cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter

variable {N : ℕ}

/-- A strip at projection cost `c` (strict upper bound for the norm of
the angular projection, using the sup norm in projection space). -/
structure Good (X : Mission) (T : Test) (s : Bands N) (f : V 3 → X.M) (c : ℝ) : Prop where
  maps : MapsTo f s.domain X.U
  cd (p) : p ∈ s.domain → CdAt (flat 3) X.M 1 f p
  short (p) : p ∈ s.domain → ∀ v ≠ 0,
    ‖sp v‖ ^ 2 < c ^ 2 * bil (X.g.first (flat 3) f p) v v
  acausal {p q} : p ∈ s.domain → q ∈ s.domain →
    X.g.Causal X.U (f p) (f q) → p = q
  hot : MapsTo f s.marks (T.hot X)
  escape (R : ℝ) : ∀ᶠ p in cocompact (V 3), p ∈ s.domain →
    ∃ z, R < ‖z‖ ∧ f p = X.σ z

class API : Prop where
  prospects (L : ℝ) {C : ℝ} (hC : 0 < C) : ∀ᶠ N in atTop,
    ∀ (X : Mission) (T : Test) (s : Bands N) (f : V 3 → X.M),
      X.Valid → s.Ok → Good X T s f (C * s.r) → Prospects X T L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip

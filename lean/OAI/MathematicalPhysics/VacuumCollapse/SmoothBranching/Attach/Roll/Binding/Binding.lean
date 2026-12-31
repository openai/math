module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Vacuum splice on a band

Local step on the interpolation of two vacua, making the result vacuum
in a collar. See L, particularly Lc1.2; Id2; Ak3.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Annular band across time zero in Cartesian coordinates. -/
def band : Set (V 4) :=
  {x | |x 0| ≤ 0.02 ∧ rad (sp x) ∈ Icc 0.04 0.2}

/-- Bounds and vacuum properties of an edit. -/
structure Edit (k : ℕ) (h radius : ℝ) (u d : V 4 → Mat 4 4) : Prop where
  symm (x) : (d x).IsSymm
  small : PDE.CBall k univ d radius
  support : ∀ x ∉ band, d x = 0
  vac : ∀ x ∈ band, |x 0| ≤ h → Coord.ricci (u + d) x = 0

/-- Near a reference vacuum metric `g`, consider a metric `u`,
vacuum outside some central region in the band. For instance take
the reference metric inside, another vacuum outside, and interpolate.

We can edit `u` so that it is vacuum throughout a fixed (perhaps much
shorter in time) part of the band, with the edit supported within
the band. Do this for a continuous path, with the edits continuous. -/
class API : Prop where
  repair (k : ℕ) (hk : 100 ≤ k) (g : V 4 → Mat 4 4)
    (hcd : ∀ x ∈ band, ContDiffAt ℝ (k + 1000 : ℕ) g x)
    (hs : ∀ x ∈ band, Sliced (g x))
    (hv : ∀ x ∈ band, Coord.ricci g x = 0)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall g (tx 0 y) 0.001) :
    ∃ h > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ u : unitInterval → V 4 → Mat 4 4,
      (∀ i, TendsCOn (k + 1000 : ℕ) (𝓝 i) u (u i) band) →
      (∀ i, ∀ x ∈ band, Sliced (u i x)) →
      (∀ i, PDE.CBall (k + 1000) band (u i - g) δ) →
      (∀ i, ∀ x ∈ band, rad (sp x) ∉ Icc 0.12 0.13 → Coord.ricci (u i) x = 0) →
      ∃ d, ∀ i, TendsCOn k (𝓝 i) d (d i) univ ∧ Edit k h (C * δ) (u i) (d i)

export API (repair)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding

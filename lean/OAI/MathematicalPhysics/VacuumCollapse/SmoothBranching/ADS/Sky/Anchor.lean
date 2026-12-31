module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark

/-!
# Entering the reference solution

The cap data at radius above `2 - δ / 2` agree with those of a global
exterior. We call this disk the anchor. Arcs go from such a disk to
launch, in the piece formalism; oriented towards the physical past,
in Canvas convention with unit macroscopic scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Real ContDiff

/-- Global exterior wall with a possibly different marking. -/
def GW (g : Rep) (mark : V 4 → cyl) : Wall (flat 4) :=
  { Canvas.wall 1 g with mark }

variable [Request] [Design] [Moment]

/-- A horizontal disk in Canvas coordinates; time in core units. -/
def slot (t : ℝ) (x : V 3) : V 4 :=
  tx (m * t) ((π / 2) • x)

/-- Agreement with exterior data on an annulus of the cap slice,
and agreement with the canonical marking on its rim. -/
structure Anchors (δ : ℝ) (g : Rep) {N : Mfd 4} (W : Wall N) (σ : V 3 → N) : Prop where
  toFace : W.ToFace σ
  mark : ∀ θ : sph 2, W.mark (σ θ.1) = (m * (2 - δ), θ)
  first (x : V 3) (hx : rad x < 1) (hr : m * (2 - δ / 2) ≤ π / 2 * rad x) :
    W.g.first (flat 3) σ x =
      (Canvas.wall 1 g).g.first (flat 3) (slot (2 - δ)) x
  dataK (x : V 3) (hx : rad x < 1) (hr : m * (2 - δ / 2) ≤ π / 2 * rad x) :
    W.g.dataK (flat 3) σ x =
      (Canvas.wall 1 g).g.dataK (flat 3) (slot (2 - δ)) x

def Anchored (δ : ℝ) (g : Rep) (P : Piece) : Prop :=
  ∃ σ, P.Foot ∞ disk σ ∧ Anchors δ g P.W σ

def Arcs (δ : ℝ) (g z : Rep) : Prop :=
  ∃ P : Piece, P.Ok ∞ ∧ Anchored δ g P ∧ ∃ f, P.Top ∞ (Launch.port z) f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

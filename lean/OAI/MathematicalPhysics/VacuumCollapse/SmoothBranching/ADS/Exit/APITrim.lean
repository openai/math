module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRetain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend

/-!
# Stopping at the exit marker

The retention and excision step (ADd, ADS exit).
Work from within the compact chart, using also the slab chart.
Given the conditional exactness hypothesis of `Retain`, a
strict model top (if any), and a slab chart as in `Pier`,
we aim to:

* retain exact vacuum at the required slab;
* give an actual piece, from the bent bottom to the marker,
  capturing the full desired range of the marker.

This does not require global injectivity of the slab chart:
only for the marker do we seek both injectivity and a genuine
stop on the piece. In a finite window we must deal with any
extra piece of marker by the upper edge (slab chart cut off by
model top).

For the bottom we specify the exact trimming radius (using the bend),
so this piece can be attached at its rim, continuing all the way
to the reflecting boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Ultra
open scoped Topology ContDiff

/-- Marker, through the trimmed bottom radius and up to `δ`
short of the late cut in a finite model. -/
def Model.Marker (m : Model) (b : Bend) (δ R : ℝ) : Set (V 4) :=
  {p | p 0 = 2*R ∧ rad (sp p) ≤ b.cut R ∧
    (m.quiet = false → slip p ≤ m.late (angle p) - δ)}

/-- Piece with a genuine stop, and vacuum on a trimmed lane.

`L` is the compactum in compact-chart coordinates; `X` places
slab coordinates in that chart. -/
structure Stopped (m : Model) (b : Bend) (k : ℕ∞ω) (ρ δ R : ℝ)
    (f : Rig) (μ : ℝ) (X : V 4 → V 4) (L : Set (V 4)) : Prop where
  piece : (f.piece μ L).Ok k
  mem : ∀ p ∈ L, p ∈ m.Room ρ ∧ 0 ≤ p 0 ∧ 0 < f.Ω p
  sliced : ∀ p ∈ L, Sliced (f.g p)
  bottom : ∀ x, tx 0 x ∈ L ↔ tx 0 x ∈ m.K ∧ rad x ≤ b.index (b.cut R)
  marker : ∀ p ∈ m.Marker b δ R, X p ∈ L
  injOn : InjOn X (m.Marker b δ R)
  below : ∀ p ∈ m.Marker b δ R, ∀ᶠ q in 𝓝 p, X q ∈ L → q 0 ≤ 2*R
  pos : ∀ p ∈ m.Marker b δ R, rad (sp p) < b.cut R → 0 < X p 0
  seat : ∀ p ∈ m.Marker b δ R, rad (sp p) = b.cut R → X p = b.seat (sp p)
  sign : ∀ p ∈ m.Marker b δ R, 0 < pd 0 X p 0
  slab : ∀ p ∈ m.Lane (-δ) R, f.Vac μ (X p)

class TrimAPI : Prop where
  trim {m : Model} {b : Bend} {k j : ℕ∞ω} {ρ a δ : ℝ} {z : Depth}
      {f : Hy Rig} {μ : Hy ℝ} {X : Hy (V 4 → V 4)}
      (blend : Blend m k ρ z f)
      (strict : m.Strict)
      (bend : b.Ok m)
      (retain : Retain m ρ z f μ)
      (pier : Pier m j ρ a z f X)
      (high : 1 ≤ j) (margin : 0 < a) (pos : 0 < δ) :
    Ev (∃ L, Stopped m b k ρ δ z.R f μ X L)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

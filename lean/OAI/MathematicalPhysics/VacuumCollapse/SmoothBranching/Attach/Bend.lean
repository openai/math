module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold

/-!
# Wrapping the cap at the horizon

In the A case the future cap is to be cut at a horizon face,
a boundary at which we must preserve *marginal* (null) outflow.
We first propagate the optical marking down through the chamber
layer; the host can then combine the layer with the quiet cap as
another quiet cap. See Ak1.2, Ak4.

`Bend` describes the propagation. `Wrapped` describes the quiet
cap with specifications required in going to middle and far
coordinates. The horizon at its bottom (the rounded fold) has
a known position in fold labels. Use this especially:

* in making the deck at the splice;
* in the reflecting application, also after perturbation
  (anchoring on an actual singular seed).

The quiet cap in `Wrapped` specifies the horizon level (aperture
of width zero). There are germs through that level; we can choose
the positive aperture separately each time we go to the middle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set World Quiet Host
open scoped Topology

/-! ## Bending back to the fold -/

/-- Optical matching across the seam.

`J` is a joint face marker. It need only be regular near the face.
It is positive on the pre side, with gradient future-null.
The reset information is for reads on the bottom surface. -/
structure Bend (k : ℕ) (L : Layer) (K : Set (V 4)) (h J : V 4 → ℝ) : Prop where
  signL {p} : p ∈ L.U → ∀ᶠ q in 𝓝 p, Sign (J q) (L.χ q)
  signK {p} : p ∈ K → ∀ᶠ q in 𝓝 p, Sign (J q) (h q)
  zeroK {p} : p ∈ K → h p = 0 → J =ᶠ[𝓝 p] h
  optical {p} : p ∈ L.U → L.χ p = 0 → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k J q ∧
    let v := Coord.gradUp L.g J q
    0 < v 0 ∧ bil (L.g q) v v = 0
  reset : L.ResetMark (J ∘ L.base)

class BendAPI : Prop where
  joint {L : Layer} {k : ℕ} (hk : 2 ≤ k) {m R : ℝ} {d e : Data} {c K h α}
    (layer : L.Fine (k + 10) R d e)
    (side : L.Horizon (k + 10) α)
    (quiet : Future (k + 10 : ℕ) m R d α 0 c K h)
    (seam : L.Meets c K) :
    ∃ J, Bend k L K h J

/-! ## Quiet fold configuration -/

/-- A quiet cap on the fold with horizon placement.

* `f` on unit vectors: section radius in the expanding chamber.
* `x`: marking from panel labels to quiet coordinates.
* `d`: outgoing fold data in quiet coordinates.
* `α`: aperture marker, kept regular even off the aperture.
-/
structure Wrapped (k : ℕ) (m R : ℝ) (f : V 3 → ℝ) (d : Data)
    (x : V 3 ≃ₜ V 3) (α : V 3 → ℝ) : Prop where
  mark : Marking x
  identity (z) : R ≤ rad z → ∀ᶠ w in 𝓝 z, x w = w
  large : 1 < R
  pos : 0 < m
  radius : ∀ θ, rad θ = 1 → f θ ∈ Icc rim stop
  sign : ∀ z, Sign (α (x z)) (lip f z)
  trans : ∀ z, α (x z) = 0 → 0 < fderiv ℝ (α ∘ x) z z
  smooth : ContDiff ℝ k α
  sep : ∃ δ > 0, ∀ y, R ≤ rad y → δ ≤ α y
  cap : ∃ c K h, Future k m R d α 0 c K h ∧ Aligned m R c
  tail : d.StaticEnd m R

/-- Kite parameters on widening a wrapped cap.

The cap that goes into the kite may differ from an original witness;
only aperture and data have to be maintained. Both the compactum
and the cap fields are allowed to change. -/
def wrapKite (m R : ℝ) (d : Data) (x : V 3 ≃ₜ V 3) (α : V 3 → ℝ) (a : ℝ)
    (c : Cartan.Cap) (K : Set (V 4)) (h : V 4 → ℝ) : Kite where
  L := Layer.empty
  a := a
  m := m
  R := R
  c := c
  K := K
  h := h
  α y := α y + a / 2
  d := d
  e := d
  x := x

/-- Graft using just the optical coordinate. -/
def bow (a : ℝ) (h : V 4 → ℝ) : Graft where
  low := -2 * a / 5
  lo := -a / 4
  last := a / 4
  hi := 2 * a / 5
  l p := a / 2 - h p
  P _ := 1
  closed := true

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

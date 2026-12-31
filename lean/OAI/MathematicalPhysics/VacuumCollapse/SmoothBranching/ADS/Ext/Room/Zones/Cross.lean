module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Motion

/-!
# Crossings and affine traces

Another criterion to check `Transport` in ADS shoulder sweeps.
We can:

* integrate in affine instead of slope time;
* use a small translation on each piece to keep the path aligned
  with a shoulder it crosses.

The translation need not preserve any invoice against a fine price;
instead the normalized *gaps* in the kernel must have enough control
along the translated path.

We give a criterion to make the choice of translation when the
shoulder is well-defined and transverse near any crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

namespace Cross

open DSL ChirpPair
variable [Zoom]

/-- Root in affine coordinates. -/
structure Head (r : K → Ruling) (x : K → Loc K) (z : K → Coord K) : Prop where
  lit : ∀ t ∈ delta, bright ((r t).chart.light (z t))
  position : ∀ t ∈ delta, (r t).chart.pos (z t) = x t
  arc : Arc (fun t => (r t).chart.light (z t))

def limit (r : Ruling) (s : Side) (y : Coord K) : K :=
  r.warp.limit s (r.warp.bend y)

/-- Signature displacement, divided by kernel scale. -/
def gap (r : Ruling) (e : K) (z y : Coord K) : K × K :=
  ((r.warp.slope y - r.warp.slope z) / e,
    (r.warp.g (r.warp.bend y) - r.warp.g (r.warp.bend z)) / e)

def appears (r : Ruling) (s : Side) (e : K) (z y : Coord K) : Prop :=
  bright (r.chart.light y) ∧ bright (limit r s y) ∧
    s.sign * (gap r e z y).1 ∈ Set.Icc (1/2) 2

def follow (z : Coord K) (ρ u : K) : Coord K :=
  (z.1, z.2 + ρ * u)

def following (z : K → Coord K) (ρ d : K → K) (u : K) (t : K) : Coord K :=
  follow (z t) (ρ t) (u + d t)

/-- Child test. -/
structure Safe (r : K → Ruling) (Q : Set (K → Loc K)) (s : Side) (e : K) (z : K → Coord K)
    (ρ : K → K) (y : K → Coord K) : Prop where
  light : Arc (fun t => (r t).chart.light (y t))
  guard : Arc (fun t => limit (r t) s (y t))
  position : ∃ x ∈ Q, ∀ t ∈ delta, (r t).chart.pos (y t) = x t
  arc_gap : Arc (fun t => gap (r t) e (z t) (y t))
  high_gap : ∀ t ∈ delta, High 0 (gap (r t) e (z t) (y t) - gap (r 0) e (z 0) (y 0))
  jac : Arc (fun t => ρ t * difZ (r t).warp.slope (y t) (0,1))

/-- Run away from the root at scale `e`. `ρ t` is *the affine unit*;
it has absorbed any factor of `e`. -/
structure Run (r : K → Ruling) (Q : Set (K → Loc K)) (s : Side) (e : K) (z : K → Coord K)
    (ρ : K → K) : Prop where
  positive : ∀ t ∈ delta, 0 < ρ t
  finite : ∃ C : ℝ, ∀ t ∈ delta, ∀ u, appears (r t) s e (z t) (follow (z t) (ρ t) u) →
    |u| ≤ K.real C
  cover : ∀ c : ℝ, ∃ (a : ℝ) (d : K → K), 0 < a ∧ Arc d ∧ (∀ t ∈ delta, High 0 (d t)) ∧
    ∀ u, |u - K.real c| < K.real a →
      (∃ t ∈ delta, appears (r t) s e (z t) (following z ρ d u t)) →
      Safe r Q s e z ρ (following z ρ d u)

/-- Affine trace criterion (for kernel bandwidth 0). -/
def AffineTrace (r : K → Ruling) (x : K → Loc K) (Q : Set (K → Loc K)) : Prop :=
  (∃ t ∈ delta, bright ((r t).chart.pad (x t))) →
  ∃ z, Head r x z ∧ ∀ s e, 0 < e → ∃ ρ, Run r Q s e z ρ

/-- A ruling ready for change of variables to affine coordinate. -/
structure Knows (r : Ruling) : Prop extends Usable r where
  slope : ∃ w : ℝ, UniformZ w r.warp.slope

/-! ## Keeping a transversal crossing -/

/-- We wish to translate through a depth zero. Points of concern
(the `danger` set) are close to that zero. `g` is a gap coordinate.
The translation has two requirements:

* small after normalizing by the gap scale `h`;
* small at threshold `T`, before normalizing.

`D t g` is the depth. `w g` is the retreat width at `t=0`.
If even `h` is tiny at threshold `T`, we need an anchor: at gap
zero, the depth already moves more slowly than its value plus the width.
-/
structure Crossing (D : K → K → K) (w : K → K) (T : ℝ) (h : K) (danger : Set K) : Prop where
  nonzero : h ≠ 0
  bounded : ∀ g ∈ danger, Price 0 (g / h)
  width : ∀ g ∈ danger, 0 < w g
  together : ∀ g ∈ danger, danger ⊆ disc T g
  hol : ∀ g ∈ danger, Hol (Function.uncurry D) (delta ×ˢ disc T g)
  high : ∀ g ∈ danger, ∀ t ∈ delta, ∀ u ∈ disc T g, High T (D t u)
  transv : ∀ g ∈ danger, Low 0 (difZ (D 0) g 1)
  anchor : ∀ g ∈ danger, High T h →
    0 < w 0 ∧ Price 0 (w 0 / w g) ∧
    ∀ t ∈ delta, High 0 ((D t 0 - D 0 0) / (|D 0 0| + w 0))

structure Shift (T : ℝ) (h : K) (d : K → K) : Prop where
  zero : d 0 = 0
  arc : Arc d
  high : ∀ t ∈ delta, High 0 (d t)
  small : ∀ t ∈ delta, High T (h * d t)

end Cross

open DSL Cross

class CrossTheory : Prop where
  transport : ∀ [Zoom] {r x Q}, AffineTrace r x Q →
    (∀ t ∈ delta, Knows (r t)) → Transport 0 r x Q
  knows : ∀ [Zoom] {ρ : Type} [Finite ρ] {w η fee : ℝ} {r : (ρ → K) → Ruling},
    Chart.Quality w η (fun v => (r v).chart) →
    Warp.Quality w fee (fun v => (r v).chart) (fun v => (r v).warp) →
    ∀ v, Knows (r v)
  tilt : ∀ [Zoom] {D w T h danger}, Crossing D w T h danger →
    ∃ d, Shift T h d ∧ ∀ g ∈ danger, ∀ t ∈ delta,
      High 0 ((D t (g + h * d t) - D 0 g) / (|D 0 g| + w g))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

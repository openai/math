module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Weather for stage calculations near the glider

A varying analytic width envelope for extending the calculations in
ADS `dstations` through a whole wake. By preserving it we can keep
the **exact** gains in differentiation costs for arbitrarily many
uses, even some rather disparate uses:

* WKB evaluation, with moves along short chords,
* radial primitives,
* Jacobi solutions.

Here we set up envelope vocabulary for the WKB application. We work
on the positive side of a depth interval, and key widths by the depth
valuation. Translation and rotation of the packets depends on the
`Sky`; exact axial symmetry in a translated family corresponds to
equality between skies differing only in their rotation coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Geo.Echo

variable [Zoom]

/-- Widths for a family in a stationary annulus.
`Z` is the claim zone (Cartesian). Width notation: larger = narrower.
`t` for time and azimuth, `rx` for depth and `ry` for angle along
the pocket loop. Fixed `mv` in a spectator. -/
structure Cloud where
  b : Ann K
  Z : Set K4
  t : ℝ → ℝ
  rx : ℝ → ℝ
  ry : ℝ → ℝ
  mv : ℝ

namespace Cloud

variable (c : Cloud)

/-- Widths over a pocket-chart center with depth price `d`. -/
def stool (p : K4) (d : ℝ) : Stool :=
  ⟨p 2, p 3, c.t d, c.rx d, c.ry d⟩

def sees (p : K4) (d : ℝ) : Prop :=
  p ∈ c.b.pocketBand ∧ c.b.pocketChart p ∈ c.Z ∧ ExactPrice d (p 2)

/-- Axial symmetry (in the sky representation) and joint widths.
No widths requested in sky rotation coordinates. -/
structure Cool (f : Sky × K4 → KC) : Prop where
  axial (x) : x ∈ c.Z → ∀ α β : Sky, α 0 = β 0 → α 2 = β 2 → f (α,x) = f (β,x)
  wx (p d) : c.sees p d → ∀ t z v : K,
    Hol (fun h : K × K4 => f (![t,z,h.1], c.b.pocketChart h.2))
      (disc c.mv v ×ˢ box (c.stool p d).fee p)

/-- The simplest associated tape: grade-independent. -/
def tape : Ledger :=
  fun _ f => Hull.Good f ∧ c.Cool (f ())

/-- Conditions for using the widths on short-chord moves.
Depth width is allowed to be much narrower (thus easier)
than the angular width along the loop.
`w` is an annulus regularity budget. -/
structure Valid (w : ℝ) : Prop where
  reg : c.b.Regular w
  depth (x) : x ∈ c.Z → 0 < c.b.level x ∧ c.b.level x ≤ c.b.a * c.b.quiet / 2
  turned (x) : x ∈ c.Z → ∀ a : Sky, a.turn.pos x ∈ c.Z
  fee (p d) : c.sees p d →
    w < d ∧ 1e6*w ≤ c.t d ∧ c.t d + 0.004*d ≤ c.ry d ∧
    c.t d + 0.004*d ≤ c.rx d ∧ d ≤ c.rx d ∧ c.rx d ≤ c.ry d + 0.48*d
  mono : Monotone c.t ∧ Monotone c.rx ∧ Monotone c.ry
  cap : ∃ C, ∀ p d, c.sees p d → c.rx d ≤ C
  rows (p d) : c.sees p d → ∀ q ∈ (c.stool p d).rows, c.b.pocketChart q ∈ c.Z

def leg (R : Set K4) (_ : K4) (q : K4) : Prop :=
  q ∈ c.b.pocketBand ∧ c.b.pocketChart q ∈ R

/-- Criterion for a move to preserve width. Either a long ride (no
depth change) or a short ride within budgets set by the stool.
`R` is the range of the inputs the move is allowed to sample. -/
def Wish (E : Move Sky) (R := c.Z) : Prop :=
  ∀ p d, c.sees p d →
    (∃ ζ H, ζ ≤ 0.004 * d ∧
      Long c.b.pocketChart (c.stool p d) ζ H (c.leg R) (fun _ _ _ => True) E) ∨
    (∃ ζ H ℓ D, Rates (c.stool p d) ζ ℓ ∧ 2 * ℓ ≤ d ∧
      0 < D ∧ ExactPrice (2 * ℓ) D ∧
      Short c.b.pocketChart (c.stool p d) ζ H ℓ D (c.leg R) (fun _ _ => True) E)

/-- Condition without the sky frame. -/
structure Clad (g : K → K4 → KMat 4 4) : Prop where
  axial (v x) : x ∈ c.Z → ∀ z, g v (AxK.rot z x) = AxK.rotM z * g v x * (AxK.rotM z).transpose
  wx (v p) : p ∈ c.b.pocketBand → c.b.pocketChart p ∈ c.Z → ∀ d, ExactPrice d (p 2) →
    Hol (fun h : K × K4 => g h.1 (c.b.pocketChart h.2))
      (disc c.mv v ×ˢ box (c.stool p d).fee p)

end Cloud

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

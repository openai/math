module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Widget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate

/-!
# Short-chord footprint formula

The recipe for D footprint scores. In each aperture each row has a grid
of centers. Over each center measure the approximate launch height
using the bend coefficient; this gives a parabolic scallop. For the
envelope score one instead uses the hull between the extreme centers.
In addition to the upper cutoff there are two others, a floor and
an aperture trim.

'Room' (angular margin) is measured relative to the aperture unit.
We trim inside the row's grid aperture except for the lip row.
The scales admit small ordinary differences of threshold in launch
height or room; we're aiming to do coverage and influence arguments
with these differences. Values beyond the working range are clipped.

See ADS `dann`, coverage, and `breact`, leak question.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open T.Glide

def Flags.sound [Zoom] (f : Flags K) : Sounding
  | false => f.through
  | true => f.envelope

namespace Scallop

/-- Data for the footprint recipe. All gaps in y units. -/
structure Chart (R : Type) where
  a : Ann R
  d : Dial R
  curvature : R → R
  /-- Distance to nearest aperture center. Ignored on a ring. -/
  doorGap : R → R
  /-- Gap to row grid (`false`) or hull (`true`). Lip data ignored on a ring. -/
  gap : Row → Bool → R → R

variable [Request] [Design]

section
variable {R : Type} [Field R] [LinearOrder R] [Roots R]

/-- Launch margin unit. -/
def unit : R := 1 / 2 ^ 10240

def clamp (r : R) : R := max 0.499 (min 0.501 r)

def heightScore (v : R) : R := (1 - v) / unit

def clip (r : R) : R := max (-20) (min 20 r)

def floorScore (d : Dial R) (x : R) : R :=
  100 * (x / d.Ldiam + 0.75)

namespace Chart
variable (c : Chart R)

def κ (y : R) : R := clamp (c.curvature y)

/-- Estimated launch height, using a given gap; with x clipped
on the left to handle very negative depths too. -/
def height (k : Row) (x y g : R) : R :=
  max (-0.25) (x / k.diam c.d) + c.κ y * (g / k.ℓ c.d) ^ 2

/-- Angular trim. -/
def air (k : Row) (y : R) : R :=
  if c.a.orient < 0 then
    if k = .lip then 20
    else 10 * ((c.d.edge c.a (k.rung + 10) - c.doorGap y) / c.d.Δ)
  else 20

def top (k : Row) (x y g : R) : R :=
  min (heightScore (c.height k x y g)) (c.air k y)

def score (s : Bool) (k : Row) (x y : R) : R :=
  if k = .lip ∧ 0 ≤ c.a.orient then -20 else
  clip (min (c.top k x y (c.gap k s y)) (floorScore c.d x))

/-- Cumulative footprint score in pocket coordinates. -/
def panel (s : Bool) (j : ℤ) (x y : R) : R :=
  Finset.univ.sup' Finset.univ_nonempty
    fun k : Row => if k.tier ≤ j then c.score s k x y else -20

end Chart
end

/-- Raw reading of a score (or other mask) via the pocket
coordinates, with a safety guard. -/
def read (a : Ann ℝ) (d : Dial ℝ) (f : ℝ → ℝ → ℝ) (off : ℝ)
    (X : Vec ℝ) : ℝ :=
  let x := a.level X
  if |x| ≤ 2 * d.Hdiam then f x (a.a * a.anyRaw X 3) else off

def Chart.flags (c : Chart ℝ) : Flags ℝ :=
  ⟨fun j => read c.a c.d (c.panel false j) (-20),
   fun j => read c.a c.d (c.panel true j) (-20)⟩

/-- Raw recipe for D footprints. -/
@[no_expose] def print (a : Ann ℝ) (d : Dial ℝ) (bend doorGap : ℝ → ℝ)
    (gap : Row → Bool → ℝ → ℝ) : Flags ℝ :=
  Chart.flags ⟨a, d, bend, doorGap, gap⟩

theorem print_eq (a : Ann ℝ) (d : Dial ℝ) (bend doorGap : ℝ → ℝ)
    (gap : Row → Bool → ℝ → ℝ) :
    print a d bend doorGap gap = Chart.flags ⟨a,d,bend,doorGap,gap⟩ := by
  rw [print]

open Ultra

/-- Used an instance of the recipe for raw flags, from
representatives of the indicated geometric data. -/
def Printed [Zoom] (a : Ann K) (d : Dial K) (doorGap : K → K)
    (gap : Row → Bool → K → K) (f : Hy (Flags ℝ)) : Prop :=
  ∃ (b : Hy (Ann ℝ)) (u : Hy (Dial ℝ)) (c e : Hy (ℝ → ℝ))
    (g : Hy (Row → Bool → ℝ → ℝ)),
    Ev (f = print b u c e g) ∧ a.Link b ∧ Reads d u ∧
    Models (bend a) c ∧
    (a.orient = -1 → Models doorGap e) ∧
    ∀ k : Row, k.Present a → ∀ s, Models (gap k s) (g k s)

end Scallop

/-- Addendum to `Foam`: away from the edges there is
a literal plateau of the reach score. -/
structure RichFoam [Request] [Design] [Zoom] (a : Ann K) (d : Dial K)
    (f : Sounding) : Prop where
  rich {k : Row} {j X} : k.Present a → k.tier ≤ j →
    -0.2 * d.Ldiam ≤ a.level X → a.level X ≤ 0.75 * k.diam d →
    d.Admit a (k.rung + 30) X → f false j X = 20

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

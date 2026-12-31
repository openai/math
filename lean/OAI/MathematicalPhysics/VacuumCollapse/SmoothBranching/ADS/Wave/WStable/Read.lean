module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Optical observations of the Jacobi modes

The measurement on the radial rays is defined in the **yard gauge**:
the aligned pump with its exact empty ray sheets.
We first put the columns in the same gauge.

Near each observation time (integer multiples of 2π), test the
columns with the optical window on a ray starting at time zero
(energy normalization there). Keep the vector of measurements
with the conjugate convention as in `Spool.listen`.

The output `ReadOK` includes:
* a joint bound through the listening band
* a *lower* bound when testing against the belt probes.
The latter uses specifically the ultra coordinates.
This is where visibility (the hstable observation) is used by
the long reversal in the backwards years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Ultra WGeo Years
open scoped Real Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

variable [Request] [Design]

section
variable [Moment]

def ear : ℝ := mid ^ (1 / 10 : ℝ)

def startListening [Tempo] : ℝ := c 196 * Real.log d⁻¹ / sigma

def endListening : ℝ := m ^ (-0.9 : ℝ)
end

namespace Loupe
variable [Scene] [Yard] [UIdx]

def jade (L : Loupe) (s : ℝ) (i : Cal) (c : ℂ) : Rep :=
  Yard.act (castHue c (L.J s i))

def testOne (L : Loupe) (s : ℝ) (n : S2) (i : Cal) (c : ℂ) : ℝ :=
  (Ray.opWin Yard.sky w (fun x => (doubled (L.jade s i c) x).map Complex.ofReal) s n).re

/-- Measurement vector on one ray in one window.
We take minus the variation of Hamiltonian (see `Ray.opWin`).
We conjugate the readings, so that complex-linear combinations
of the columns correspond to pairings against this vector. -/
def read (L : Loupe) (s : ℝ) (n : S2) : Tune :=
  WithLp.toLp 2 fun i =>
    if i.vol ≤ ear then ⟨L.testOne s n i 1, L.testOne s n i Complex.I⟩ else 0

variable [Pace]

structure ClearSound (L : Loupe) (s : ℝ) : Prop where
  continuous : Continuous (L.read s)
  test (n : S2) (i : Cal) (hi : i.vol ≤ ear) (c : ℂ) :
    L.testOne s n i c = (conj (L.read s n i) * c).re
  real (n : S2) : Tune.real (L.read s n)
  inv (n : S2) : L.read s (-n) = Tune.inv (L.read s n)
  small (n : S2) : ‖L.read s n‖ ≤ cost * √sigma

variable [Dial]

structure Observes (L : Loupe) (z : Spool) (p : Palette) : Prop where
  windows (j : ℕ) (hj : j ≤ endListening) : L.ClearSound (2 * π * j)
  detects (u : Dial.V) (n : ℕ) :
    startListening ≤ n → n ≤ endListening →
    ‖u‖ ≤ cost * ‖z.listen (fun j =>
      ∫ ω : S2, p.mix u (ω.val 2 / belt) • L.read (2 * π * j) ω ∂area2) n‖

end Loupe

class ReadOK [Scene] [Pace] [Dial] [Paint] [Rack] [Lumen] [Yard] : Prop where
  observes : Ev (loupe.Observes spool palette)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

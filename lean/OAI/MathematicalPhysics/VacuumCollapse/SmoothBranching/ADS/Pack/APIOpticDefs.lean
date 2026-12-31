module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.APIPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Optical potentials

`optic` is the Wigner expectation of the optical symbol F/2 for a probe of
given twistor. For a horizontal twistor this has a delay interpretation
(WBase). We use the plane formula with cutoff taken to infinity. This
regularizes log singularities at length zero by using the distributional
pairing, as required. In fact many pairings become exactly stationary
at large cutoff.

The corresponding expression in one flat chart is `afOpt`:
Wigner expectation of

      D²/2 (log D + L − log b − 1)

(ADS); D the position determinant length over two,
b = |twX Z W|. Again we use a cutoff.

Use soft packets even if not of definite helicity. Like `kwig` these
take a ket and a bra, in that order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Optical potential with cutoff. -/
def opticCut (T : K) (a b : WallOsc) (Z : Zond) : KC :=
  ∫ᶻ W, Plane.symbolCut T Z W • kwig a b W

/-- Optical potential. -/
def optic (a b : WallOsc) (Z : Zond) : KC :=
  Plane.atInfinity (fun T => opticCut T a b Z)

/-- Scalar kernel of the flat potential with cutoff. -/
def afOptWeight (T L : K) (Z W : Zond) : K :=
  let d := detSq (Z.1,W.1)
  d / 2 * (Plane.logCut T (K.sqrt d) + L - Plane.logCut T (twX Z W).abs - 1)

/-- Flat optical potential with cutoff. -/
def afOptCut (T L : K) (x y : Rad) (Z : Zond) : KC :=
  ∫ᶻ W, afOptWeight T L Z W • kwig x y W

/-- Flat optical potential. -/
def afOpt (L : K) (x y : Rad) (Z : Zond) : KC :=
  Plane.atInfinity (fun T => afOptCut T L x y Z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

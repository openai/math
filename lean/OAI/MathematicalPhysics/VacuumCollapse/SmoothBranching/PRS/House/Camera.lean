module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Base

/-!
# Two-chamber equations

Camera coefficient selection, partition of unity on the collar, and raw
choice of damping. The same settings are used in all three regimes:
exact emission, focusing solution, and the pins at which we solve or
test a linearized equation.

The stress origin subtracted in the camera equation allows using
*identical linearizations*, also at approximate metrics. With the
camera parameters held fixed, the variation of the chamber equation
around the given metric is exactly the variation `band` times the feed
multiplier. This strategy is helpful for comparison of rough and
eikonal corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Matrix
open Render (VField grav)
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

/-- Chamber equation parameters from Cartesian settings and stress. -/
def outParam (b : Bool) (d a : VField) (w : Fabric) : V 4 → Param :=
  params (outS b d a) sigma (lensStress (putAt b) w) 0

/-- Linearized chamber equation at a calibrated metric. -/
def outP (b : Bool) (g : Fabric) (d : VField) (y : V 4) : LC SymIx ℝ :=
  form.lin (outParam b d (-gau d g) (grav g) y, j2 (outU b g) y)

/-- Collar transition. -/
def swatch : V 4 → ℝ :=
  (port false).indicator fun x =>
    Real.smoothTransition (125 - 1000 * rad (sp (getAt false x)))

/-- Partition on the punctured spacetime. -/
def tint : Bool → V 4 → ℝ
  | false => swatch
  | true => puncture fun x => 1 - swatch x

/-- Chart contribution to the raw choice of Cartesian damping. This is
chosen so that the chamber-normalized damping is exactly the slice vector
(-column 0 of the inverse metric). -/
def wick (b : Bool) (g : Fabric) (x : V 4) : V 4 :=
  let y := getAt b x
  let J := lensX (putAt b) y
  (Real.sqrt |J.det|)⁻¹ • (J *ᵥ (-(gout b g y)⁻¹.col 0))

/-- Raw choice of damping. -/
def amp (g : Fabric) (α : ℝ) : VField :=
  fun x => α • (tint false x • wick false g x + tint true x • wick true g x)

/-- Principal matrix. -/
def outA (b : Bool) (g : Fabric) (y : V 4) : Mat 4 4 :=
  psym (outU b g y)

/-- Cutoff enabled throughout a neighborhood of the .138 ball. -/
def threadLevel (b : Bool) : V 4 → ℝ :=
  (port b).indicator fun x =>
    Real.smoothTransition ((0.1385 - rad (sp (getAt b x))) / 0.0004)

def threadCut (b : Bool) (x : V 4) : ℝ :=
  Real.smoothTransition (2 * threadLevel b x - 1)

/-- Carry a coefficient from a chamber into a Cartesian zone. -/
def thread {E : Type*} [SMul ℝ E] (b : Bool) (u : V 4 → E) (x : V 4) : E :=
  threadCut b x • u (getAt b x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail

/-!
# Marker readings on the reference packets

API: leading spin and tidal readouts at the center, for the purposes of
frame calibration (and nonvanishing of a mixed electric signal).
Reflecting proof, ADS `iprice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix
open scoped Matrix

namespace Phosphor

variable [Request] [Design] [Block] [Loom]
variable [Loft] [Tide]

/-- Flat neutral electric reading at a non-satellite site. -/
def spark (i : Site) (χ : Signal) : K :=
  ∫ᶻ w, (kip2 (Loft.o.X i w) (Tide.op χ (Loft.o.X i w))).re ∂gridZ

/-- Flat neutral axial spin at primary. -/
def spin : K :=
  ∫ᶻ w, (kip2 (Loft.o.X 0 w) (Tide.spin (Pi.single 2 1) (Loft.o.X 0 w))).re ∂gridZ

def Mixed (χ : Signal) : Prop :=
  ∀ t, (χ t).2 = 0 ∧ ∀ i j, (χ t).1 i j ≠ 0 → i = 2 ∧ j ≠ 2

def Zonal (χ : Signal) : Prop :=
  ∀ t, (χ t).2 = 0 ∧ ∀ i j, (χ t).1 i j ≠ 0 → i = 2 ∧ j = 2

/-- Primary tilt derivative matrix. -/
def turn (χ : Fin 2 → Signal) : KMat 2 2 :=
  Matrix.of fun i j => spark 0 (Tide.dTilt (lat j) (χ i))

end Phosphor

open Phosphor

class Phosphor [Request] [Design] [Block] [Loom] [Loft] [Tide] : Prop where
  pole : ExactPrice 0 Phosphor.spin

  clock : ∃ χ, BroadAt 0 χ ∧ Zonal χ ∧
    ExactPrice 0 (spark 0 (Tide.grad χ))

  tilt : ∃ χ, (∀ i, BroadAt 0 (χ i) ∧ Mixed (χ i)) ∧
    Price 0 (turn χ) ∧ ExactPrice 0 (turn χ).det

  azimuth : ∃ i, i ≠ 0 ∧ (Loft.tray i).flag 0 = 0 ∧
    ∃ χ, BroadAt 0 χ ∧ Mixed χ ∧
      ExactPrice 0 (spark i (Tide.dTilt (Pi.single 2 1) χ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

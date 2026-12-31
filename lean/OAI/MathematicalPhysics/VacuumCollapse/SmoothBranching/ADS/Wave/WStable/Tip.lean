module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Fan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs

/-!
# Tips of the sideband fan

Idealized block conclusion for the horizontal and vertical sectors
with sideband number of magnitude at most one, for the reflecting
proof (ADS hstable). Time goes into the past, in target-rate units.

One block has no stability guarantee; we track its fast growth
coordinates. In this block also certify observation: measure the
Hamiltonian-dual subspace by probing a whole profile near the
equator. It is enough for a length-two observability test to succeed
in the vertical limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fan Pack WGeo Mem ZoomCalc
open scoped Matrix

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

/-- Probe an exceptional row via the dual point of the block.
The argument `y` is in belt coordinates, using future direction. -/
def torch (L : K) (v : pins.V) (y : K) : K :=
  let Z : Zond := ((2 : K) • momUnit (KS2.longitude 0 (plume * y)), 0)
  ∑ i, (afOpt L (X i) (-KC.I • emit 0 false v i) Z).re

/-- Multiplier converting Hessian to rate units with reversal. -/
def cursor : K :=
  -(K.real book.factor * K.real target * plank)⁻¹

def Flaring (L : K) (d : TrackDial pins) : Prop :=
  ∃ (C : Matrix (Fin d.m) (Fin d.m) ℝ)
      (Q : Matrix Chamber (Fin d.m) ℝ),
    Shadows (plume • d.C) C ∧ C.det ≠ 0 ∧
    (∀ y y', Shadows y y' →
      Shadows (d.Pᵀ *ᵥ (fun i => torch L (d.y i) y))
        (Qᵀ *ᵥ (fun i => erf (y' / book.width i)))) ∧
    ∀ x, Q *ᵥ x = 0 → Q *ᵥ (C *ᵥ x) = 0 → x = 0

variable [Through]

class PolarGap : Prop where
  stable {L k : K} (hL : Price 0 L) (hk : |k| = 1) :
    (band L cursor k false).Stable (c 19)
  exception {L : K} (hL : Price 0 L) :
    ∃ d : TrackDial pins, d.m ≤ 100 * book.n ∧
      (band L cursor 0 false).Exception (c 19) sharp d ∧ Flaring L d

class LevelGap : Prop where
  stable {L k : K} (hL : Price 0 L) (hk : k = 0 ∨ |k| = 1) :
    (band L cursor k true).Stable (c 19)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

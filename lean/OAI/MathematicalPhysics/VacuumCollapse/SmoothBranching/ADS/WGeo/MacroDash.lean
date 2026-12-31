module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroNeedle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Meridional radial test

Interface for blue-shift control. Concerns through-rays in the primary chart,
on which the leading optical delay is AF self-delay minus that on the radial ray
with same direction, using the ideal primary (all colours included).
We require common leading order with gradients away from tracking tests,
control of axial torque throughout, weak escape at infinity, and, on meridians
at zero delay, a weight allowing small backward frequency increase.

ADS §H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open scoped ContDiff Matrix Topology

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

namespace Dash

/-- The ideal primary at phase φ. -/
def choir (φ : Word) : Rad :=
  fun z => ∫ᶻ w, KC.phase (φ ⬝ᵥ w) • Prime.stem.X w z ∂gridZ

/-- Normalized AF difference, through-ray labelled by y and momentum p. -/
def f (φ : Word) (z : (Fin 3 → K) × (Fin 3 → K)) : K :=
  let n := KSph.toSph z.2
  let w := choir φ
  krad z.2 / K.real book.factor *
    ((Pack.afOpt 0 w w (needle n z.1)).re - (Pack.afOpt 0 w w (needle n 0)).re)

def fx (φ : Word) (z : (Fin 3 → K) × (Fin 3 → K)) : Fin 3 → K :=
  fun i => difZ (f φ) z (Pi.single i 1, 0)

def fp (φ : Word) (z : (Fin 3 → K) × (Fin 3 → K)) : Fin 3 → K :=
  fun i => difZ (f φ) z (0, Pi.single i 1)

structure Test (R : ℝ) (G : V 3 × V 3 → ℝ) : Prop where
  pos : 0 < R
  smooth : ContDiff ℝ 1 G
  bounded : ∃ C, ∀ z, |G z| ≤ C
  axial {y p} (hp : krad p = 1) (py : Price (-c 68) y) (ly : Limited y) (φ : Word) :
    Shadows (cross3 y (fx φ (y, p)) 2 + cross3 p (fp φ (y, p)) 2) 0
  far {y p} (hp : krad p = 1) (py : Price (-c 68) y) (ly : ¬Limited y) (φ : Word) :
    ¬Limited (f φ (y, p)) ∧ Shadows (fx φ (y, p)) 0
  near {y p} {b n : V 3} (hp : krad p = 1) (py : Price (-c 68) y)
      (sy : Shadows y b) (sp : Shadows p n)
      (free : R ≤ rad b ∨ |cross3 b n 2| ≤ R⁻¹) :
    ∃ (a : ℝ) (X P : V 3),
      (∀ φ, Shadows (f φ (y, p)) a ∧ Shadows (fx φ (y, p)) X ∧ Shadows (fp φ (y, p)) P) ∧
      (cross3 b n 2 = 0 → a = 0 →
        -target / (2 * ((c 9 : ℝ) + 1)) ≤
          -(n ⬝ᵥ X) + fderiv ℝ G (b, n) (P, -X + (X ⬝ᵥ n) • n))

end Dash

class DashTheory : Prop where
  test : ∃ R G, Dash.Test R G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

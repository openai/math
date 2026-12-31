module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Slope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Scales
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Primary current asymptotics

Reflecting proof, ADS chapter H (radial rates). Input for finite-order
shear design. Before steering and higher-order corrections, we look at
the momentum velocity at the compensated primary. Here are the
asymptotics we use:

* energy rate and meridional drift away from the equatorial layer;
* the resolved meridional profile *in* that layer.

The tuning of the slope itself is specified separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem

/-- Iterated one-variable `difZ`. -/
def turnD [Zoom] : ℕ → (K → K) → K → K
  | 0, f => f
  | j + 1, f => fun z => difZ (turnD j f) z 1

variable [Request] [Design] [Book]

/-- Belt z-velocity profile, in slow time. -/
def beltProfile (y : ℝ) : ℝ :=
  ∑ i, (book.kick i / target) * erf (y / book.width i)

variable [Block] [Loom] [Prime]

local notation "x₀" => Prime.stem.X
local notation "F" => afWind Prime.stem.X

open Matrix in
class BeltTheory : Prop where
  width : RegularZ (1 - a₀) F Set.univ
  price : Price 0 F
  rate (n : KS2) (z : ℝ) (hz : Shadows (n.val 2) z) :
    Shadows (F n ⬝ᵥ n.val)
      (book.factor * (book.equator + (book.pole - book.equator) * |z|))
  outside (n : KS2) (h₀ : 0 ≤ n.val 2) (h₁ : n.val 2 < 1)
      (hout : ¬ Limited (n.val 2 / plume)) (z : ℝ) (hz : Shadows (n.val 2) z) :
    Shadows (aftilt x₀ n / (1 - n.val 2 ^ 2))
      ((book.pole + book.equator + (book.pole - book.equator) * z) / (1 + z) / target)
  inside (j : ℕ) (y : K) (y₀ : ℝ) (hy : Shadows y y₀) :
    Shadows (turnD j (fun t => aftilt x₀ (KS2.longitude 0 (plume * t))) y)
      (iteratedDeriv j beltProfile y₀)
  odd (n) : F (-n) = -F n
  spin (a n) : F (KS2.rotate (KS3.az a) n) =
    KS3.rotate (KS3.az a) *ᵥ F n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

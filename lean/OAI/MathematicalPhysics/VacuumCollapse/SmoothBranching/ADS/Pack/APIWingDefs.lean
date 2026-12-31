module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle

/-!
# Angularly averaged characteristic

* `wing`: ADS equation, with a probe twistor.
* `haze`: for a characteristic averaged over complex phases, this
  extracts a radial density corresponding to F/2. Integrate from 0 to
  a cutoff to give the optical potential with that cutoff.
  The same operation occurs in the quantum calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- The phase character associated to off-Cartan moments. -/
def feather (r : KC × KC) (Z W : Zond) : KC :=
  KC.phase ((conj r.1 * twX Z W + conj r.2 * twY Z W).re)

/-- Characteristic. Uses Wigner pushed by scaling the twistor by √s,
as with energy-rescaled coordinates. -/
def wing (s : K) (a b : WallOsc) (Z : Zond) (r : KC × KC) : KC :=
  ∫ᶻ W, feather r Z (K.sqrt s • W) * kwig a b W

/-- Average over angles, leaving two radial variables. -/
def cloud (g : KC × KC → KC) (t s : K) : KC :=
  ∫ᶻ φ, ∫ᶻ ψ, g (t • KC.phase φ, s • KC.phase ψ) ∂circleZ ∂circleZ

/-- Axis/cone radial operator. At each t, examines the second radial
variable at 0 and t, and its second derivative at 0. The subtraction
cancels the singularity at t=0 when G is smooth and even in that variable. -/
def fog (G : K → K → KC) (t : K) : KC :=
  t⁻¹ • ((-2 : K) • iterZ 2 (G t) 0 1 - (4/t^2) • (G t 0 - G t t))

/-- Both axes. -/
def haze (G : K → K → KC) (t : K) : KC :=
  (2⁻¹ : K) • (fog G t + fog (Function.swap G) t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

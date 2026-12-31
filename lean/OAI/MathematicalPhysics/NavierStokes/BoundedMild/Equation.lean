module

public import OAI.Analysis.Volterra.Equation
public import OAI.Analysis.HeatKernel.LebesgueOperators
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.Analysis.VectorCalculus.OuterProductLp

/-!
# Bounded mild Navier–Stokes evolution

See IV, "Evolution from bounded data". Paths take values in L∞ and are
continuous away from zero; the equation can be read there as a Bochner
integral identity. We package this as a `Volterra` equation.

For the fluid interpretation take positive viscosity `ν` and
`Solenoidal` input; the mild equation makes sense without assuming
solenoidality. See `Core` for the local theory.
-/

open OAI.Analysis HeatKernel NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section
open _root_.MeasureTheory
open scoped ENNReal

namespace BoundedMild
open scoped FastNormed FastVector FastLp

/-- Tensor product, as an `Lp` bilinear map (when 1/r = 1/p + 1/q). -/
def outerLp (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (𝕜 : Type) [RCLike 𝕜] :
    Leb p (V 3 𝕜) →L[𝕜] Leb q (V 3 𝕜) →L[𝕜] Leb r (Mat 3 3 𝕜) :=
  outerProductLp volume 3 3 p q r 𝕜

section
variable {𝕜 : Type} [RCLike 𝕜] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

local notation "X" => V 3 𝕜

theorem outerLp_ae (h : p⁻¹ + q⁻¹ = r⁻¹) (u : Leb p X) (v : Leb q X) :
    outerLp p q r 𝕜 u v =ᵐ[volume] fun x => outer (u x) (v x) :=
  coeFn_outerProductLp h u v

end

section

local notation "X" => Leb ⊤ R3
local notation "Ten" => Leb ⊤ (Mat 3 3)

def free (ν : ℝ) (f : X) (t : ℝ) : X :=
  heatLp ⊤ ⊤ (ν * t) f

def kernel (ν t s : ℝ) : Ten →L[ℝ] X :=
  -(stokesLp ⊤ ⊤ (ν * (t - s)))

def flux (_ : ℝ) (u : X) : Ten :=
  outerLp ⊤ ⊤ ⊤ ℝ u u

/-- Mild solution on `[0,T]`. -/
abbrev Solves (ν : ℝ) (f : X) (T : ℝ) (u : ℝ → X) :=
  Volterra.Solves 0 T (kernel ν) flux (free ν f) u

/-- Maximal bounded mild lifespan. -/
def lifespan (ν : ℝ) (f : X) : EReal :=
  Volterra.life 0 (kernel ν) flux (free ν f)

/-- Bounded mild solution on `[0, lifespan ν f)`. -/
def solution (ν : ℝ) (f : X) : ℝ → X :=
  Volterra.sol 0 (kernel ν) flux (free ν f)

/-- The pointwise velocity, for positive times below `lifespan`. -/
def velocity (ν : ℝ) (f : X) (t : ℝ) : R3 → R3 :=
  contRep (solution ν f t)

theorem continuous_velocity (ν : ℝ) (f : X) (t : ℝ) : Continuous (velocity ν f t) :=
  (contRep _).continuous

theorem norm_velocity_le (ν : ℝ) (f : X) (t : ℝ) (x : R3) :
    ‖velocity ν f t x‖ ≤ ‖solution ν f t‖ :=
  norm_contRep_apply_le _ x

/-- Open time interval on which smoothing holds. -/
def positiveTimes (ν : ℝ) (f : X) : Set ℝ :=
  {t | 0 < t ∧ t < lifespan ν f}

theorem mem_positiveTimes {ν : ℝ} {f : X} {t : ℝ} :
    t ∈ positiveTimes ν f ↔ 0 < t ∧ t < lifespan ν f := Iff.rfl

theorem isOpen_positiveTimes (ν : ℝ) (f : X) : IsOpen (positiveTimes ν f) :=
  isOpen_Ioi.inter (isOpen_lt continuous_coe_real_ereal continuous_const)

end
end BoundedMild

end

end

end OAI.MathematicalPhysics.NavierStokes

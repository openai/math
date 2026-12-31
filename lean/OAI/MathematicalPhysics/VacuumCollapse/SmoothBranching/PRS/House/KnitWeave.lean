module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactSleeve

/-!
# Multipliers for fields in a chamber

We weave the two formulations of the wave problem.

* Cartesian variables for metric variation and stress, on punctured
  spacetime (quotient by echo). Used on a closed chamber (`zone`).
* Chamber variables, for the chart code variation and acceleration
  source, on time × spatial torus. Used on the corresponding closed ball.

These are linear operations on functions, with cutoffs beyond the zone.
They'll let us pass back and forth in the supported problem on a chamber.
Cf. PRS III.F and III.I (mild operators, wave estimates, normalization
and change of variables in exact solution). See also `House.Base` for
the fiber maps, `outL` and `outM`.

Complex fields (for spectral/twist problems) have their two components
separate on the Cartesian side. We're just transforming the real and
imaginary parts independently.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl EAlg

local notation "G" => Ten ℝ
local notation "N" => Mat 10 10
local notation "Gℂ" => Ten ℂ

/-! ## With any multiplier -/

namespace Knit

/-- Fiberwise multiplication. -/
def multiply (M : V 4 → N) : Fabric →ₗ[ℝ] Fabric :=
  LinearMap.piMap fun x => (M x).mulVecLin

/-- Multiply and carry to chamber. -/
def windR (b : Bool) (M : V 4 → N) : Fabric →ₗ[ℝ] Ground G :=
  (sector b).comp (multiply M)

/-- Carry back from chamber, then multiply (typically by another multiplier,
inverse on the region of interest). -/
def unwindR (b : Bool) (M : V 4 → N) : Ground G →ₗ[ℝ] Fabric :=
  (multiply M).comp (sleeve b)

def wind (b : Bool) (M : V 4 → N) : (Fin 2 → Fabric) →ₗ[ℝ] Ground Gℂ :=
  spin.toLinearMap.comp ((windR b M).compLeft (Fin 2))

def unwind (b : Bool) (M : V 4 → N) : Ground Gℂ →ₗ[ℝ] (Fin 2 → Fabric) :=
  ((unwindR b M).compLeft (Fin 2)).comp spin.symm.toLinearMap

end Knit

/-! ## Variation and stress transports

`coat` acts on metric variations, `feed` on stress. The prefixed `un` means
transport in reverse. The suffix `R` is for real fields.
-/

open Knit

def coat (b : Bool) (g : Fabric) : (Fin 2 → Fabric) →ₗ[ℝ] Ground Gℂ :=
  wind b (thread b (outL b g))

def feed (b : Bool) (g : Fabric) : (Fin 2 → Fabric) →ₗ[ℝ] Ground Gℂ :=
  wind b (thread b (outM b g))

def uncoat (b : Bool) (g : Fabric) : Ground Gℂ →ₗ[ℝ] (Fin 2 → Fabric) :=
  unwind b (thread b (fun y => (outL b g y)⁻¹))

def unfeed (b : Bool) (g : Fabric) : Ground Gℂ →ₗ[ℝ] (Fin 2 → Fabric) :=
  unwind b (thread b (fun y => (outM b g y)⁻¹))

def coatR (b : Bool) (g : Fabric) : Fabric →ₗ[ℝ] Ground G :=
  windR b (thread b (outL b g))

def feedR (b : Bool) (g : Fabric) : Fabric →ₗ[ℝ] Ground G :=
  windR b (thread b (outM b g))

def uncoatR (b : Bool) (g : Fabric) : Ground G →ₗ[ℝ] Fabric :=
  unwindR b (thread b (fun y => (outL b g y)⁻¹))

def unfeedR (b : Bool) (g : Fabric) : Ground G →ₗ[ℝ] Fabric :=
  unwindR b (thread b (fun y => (outM b g y)⁻¹))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

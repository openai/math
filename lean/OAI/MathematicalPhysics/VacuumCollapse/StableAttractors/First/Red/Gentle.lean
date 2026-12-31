module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gentle ray bounds

All in punctured coordinates. The budget uses the change in *radius*,
while the flow uses the clock ds = dx⁰/r.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

abbrev RayPt := X 4 × X 3

/-- Domain of the ray-coordinate flow. -/
def rays : Set RayPt := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}

def rayField (g : Met) (z : RayPt) : RayPt :=
  len z.1 • wind g z.1 z.2

def rayFlow (g : Met) (s : ℝ) : RayPt → RayPt :=
  Ode.flow (fun _ => rayField g) 0 s

/-- Normalized frequency. -/
def rayFreq (z : RayPt) : ℝ := len z.1 * len z.2

/-- Size for tangent variations. -/
def width (z dz : RayPt) : ℝ :=
  max (len dz.1 / len z.1) (len dz.2 / len z.2)

/-- A comparison at one outgoing step: bounds both ways on frequency and
on the differential, relative to the endpoints' own scales. -/
def gentleStep (g : Met) (s : ℝ) (z : RayPt) (C : ℝ) : Prop :=
  let w := rayFlow g s z
  rayFreq w ≤ C * rayFreq z ∧
  rayFreq z ≤ C * rayFreq w ∧
  ∀ dz,
    let dw := fderiv ℝ (rayFlow g s) z dz
    width w dw ≤ C * width z dz ∧
    width z dz ≤ C * width w dw

/-- Bounds on every outgoing step with a small margin in rate. -/
def GentleBound (g : Met) (ν K : ℝ) : Prop :=
  1 ≤ K ∧ ∃ μ ∈ Set.Icc 0 (ν - 1/K), ∀ z ∈ rays, ∀ s : ℝ, 0 ≤ s * z.1 0 →
    gentleStep g s z (K * (len (rayFlow g s z).1 / len z.1) ^ μ)

def Gentle (g : Met) (ν : ℝ) : Prop :=
  ∃ K, GentleBound g ν K

/-- Gentle rate required to solve transport through n derivatives. -/
def rate (n : ℕ) : ℝ := 1 / (1000 * (n + 10 : ℝ))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

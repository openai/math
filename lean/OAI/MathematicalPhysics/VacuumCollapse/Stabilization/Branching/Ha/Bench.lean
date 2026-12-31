module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Duty
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopMachine
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Wave machines of reduced systems

For applying linear wave theory. `realMach` is the machine of the
linearization (plus possible damping); `mach` uses no delay and allows
paraproducts. We use globally smooth ("clipped") systems, which have
the same local coefficients as the original at admissible states in a
chamber (provided readings are also taken in the chamber).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Branching.Micro SmoothBranching.Micro Branching.EAlg SmoothBranching.EAlg

local notation "G" => Ten ℝ

def Scene.realMach (s : Scene) (γ : ℕ) (d : He.Damp) (k : ℝ)
    (u : Ground G) : Machine SymIx where
  lc := (clip γ).lc s u
  choice := .actual
  damp := d
  k := k
  delay := (clip γ).delay s u

def Scene.mach (s : Scene) (γ : ℕ) (d : He.Damp) (k : ℝ)
    (c : WaveChoice 3) (u : Ground G) : Machine SymIx where
  lc := (clip γ).lc s u
  choice := c
  damp := d
  k := k
  delay := .off

/-- The shrinking chamber. -/
def shopI : Shop where
  out := ball 0.133
  inner _ := ∅
  st := ballStencil

/-- The expanding chamber with homogeneous inflow. -/
def shopE (_r : ℝ) : Shop where
  out := Set.univ
  inner _ := ballE 0.130
  st := ballStencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

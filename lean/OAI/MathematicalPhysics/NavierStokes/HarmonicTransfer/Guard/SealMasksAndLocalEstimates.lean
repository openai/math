module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.Analysis.AsymptoticField.Trajectory.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] [p : Params]

/-- In a zone, even along perturbed trajectories, log growth of variations stays
within budget. -/
def LogZone (v : Wind) (I : Set 𝓡) (z : 𝓡 → AsymptoticVector3 → Prop) (ε B : ℝ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → Icc a b ⊆ I → ∀ ⦃q : CTrail⦄,
    q.Along (Icc a b) ε v → (∀ t ∈ Icc a b, z t (q.x t)) → q.Bill (Icc a b) B

/-- Polynomial (rather than exponential) version. -/
def TameZone (v : Wind) (I : Set 𝓡) (z : 𝓡 → AsymptoticVector3 → Prop) (ε B : ℝ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → Icc a b ⊆ I → ∀ ⦃x : CCurve AsymptoticVector3⦄,
    x.Tracks (Icc a b) ε v → (∀ t ∈ Icc a b, z t (x t)) → x.Calm (Icc a b) ε v B

/-- Final tolerance for trajectories and variations. -/
abbrev toll : ℝ := micro 290

/-- Final coarse polynomial budget (sharp norm). -/
abbrev tame : ℝ := large 280

/-- Exterior logarithmic budget (sharp norm). -/
abbrev logBudget : ℝ := logCost 166

/-! ## Inter-slot comparisons -/

/-- Child-slot coordinates for a parent point at time `t`. -/
def inside (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := Nscl • (x - Slot.center t)

/-- Parent coordinates of a child point at parent time `t`. -/
def outside (t : 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 := Slot.center t + Nscl⁻¹ • y

/-- Report the parent velocity in the child's moving frame,
at child time `s`. -/
def inbound (v : Wind) : Wind := fun s y =>
  Nscl⁻¹ • (v (Slot.phi s) (outside (Slot.phi s) y) + Slot.boost)

open Slot in
theorem fderiv_inbound (v : Wind) (s x) : fderiv 𝓡 (inbound v s) x =
    (Nscl ^ 2)⁻¹ • fderiv 𝓡 (v (phi s)) (outside (phi s) x) := by
  change fderiv 𝓡 (Nscl⁻¹ • fun y => v (phi s) (center (phi s) + Nscl⁻¹ • y) + Slot.boost) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_add_const,
    fderiv_comp_smul (f := fun y => v (phi s) (center (phi s) + y)),
    fderiv_comp_add_left, ← mul_smul, ← sq, inv_pow]
  rfl

/-- Avoidance zone required (after child ramp)
for the one-slot estimates. -/
def SeePole (t : 𝓡) (x : AsymptoticVector3) : Prop := ‖rf * Slot.rStar‖ < ‖x - Slot.center t‖

/-! ## Seals -/

abbrev Stamp := 𝓡 → AsymptoticVector3 → 𝓡

/-- Requirements of a seal. Level 1 inside, level 0 outside, a transition
zone of collars. Use the power-small variation bound as a non-crossing
lemma, with standard level buffers. -/
structure Seal (v : Wind) (I : Set 𝓡) (ψ : Stamp) : Prop extends CMask I ψ tame where
  /-- Value transported up to power-small errors along all admissible curves. -/
  holds ⦃a b⦄ : a ≤ b → Icc a b ⊆ I → ∀ ⦃x : CCurve AsymptoticVector3⦄,
    x.Tracks (Icc a b) toll v → ‖ψ b (x b) - ψ a (x a)‖ < 1

def shade (r : 𝓡) : 𝓡 := max 0 (min 1 (2 - r))

/-- Radial profile used for seals. -/
def roundMask (R : 𝓡) (x : AsymptoticVector3) := shade (clen x / R)

/-- Coordinates normalizing the oval. -/
def ovalCoord (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => x i / (if i = 2 then J ^ 2 else csqrt rf)

/-- Initial ellipsoid mask in aperture (unit bore) coordinates. -/
def oval (x : AsymptoticVector3) : 𝓡 := shade (clen (ovalCoord x))

def minus : Stamp := fun _ => roundMask sRad

/-- The three seals defined by transport (the minus seal is explicit). -/
class Rooms where
  q : Stamp
  e : Stamp
  d : Stamp

/-! ## Field comparison inputs -/

variable [Keel]
open Keel

class Seaworthy : Prop where
  vehicle : CVehicle life v (large 275)

/-- Reference-to-reference comparison, in child coordinates:
throughout its arena up to issue, and under a clearance condition
throughout its life.
-/
class Neighbors : Prop where
  gap {s x} : s ∈ life → x ∈ arena → (s ≤ 0 ∨ ‖rf * Rc‖ < ‖x‖) →
    VGap v (inbound v) toll s x

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement

/-!
# Potentials of incident port fields

Paper II A17: regular and exterior harmonic incidents, instantaneous,
in terminal units (lab coordinates unless specified). Each is extended smoothly as a potential
outside the region of agreement; these extensions are purely bookkeeping,
not necessarily harmonic there.

Conventions: see `Slot.AssemblyCoordinates` for units. Incident velocities do **not**
include the axial boost.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Slot Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] [Params] {d : ℕ}

namespace Incident

/-- Radial cutoff at unit radius. -/
def bump (x : AsymptoticVector3) : 𝓡 := rCut 2 1 x

/-- Potential of regular slot port, cutting off at large terminal radius
`Nscl`. Slot point is `rStar • x`. -/
def lum (j : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 :=
  Nscl / vStar *
    (bump (Nscl⁻¹ • x) * VJet.cpotential j (Nscl⁻¹ • x))

/-- Potential of child's exterior port, cutting off the singularity about
the moving origin on terminal radius `Rc⁻¹`. Uses **moving** frame coordinates. -/
def shade (j : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 :=
  (rStar * vStar)⁻¹ *
    ((1 - bump (Rc • x)) * VJet.couterPotential j (Rc • x))

/-- To moving-frame coordinates from lab terminal coordinates. -/
def rel (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := x + (t * U) • asymptoticUnitVec 2

/-- Potential of incident fields, lab frame, terminal units. -/
def veil (t : 𝓡) (j k : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 :=
  lum j x + shade k (rel t x)

/-- Slot velocity of a terminal potential. -/
def slotVel (φ : 𝓡 → AsymptoticVector3 → 𝓡) (s : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  fun x => vStar • cgrad univ (φ (term s)) (rStar⁻¹ • x)

/-- Zone of harmonicity and agreement with the instantaneous port fields. -/
def zone (s : 𝓡) (x : AsymptoticVector3) : Prop :=
  ‖x‖ < ‖Rc‖ ∧ (s ≤ 1 ∨ ‖Nscl‖⁻¹ < ‖x - center s‖)

/-- Incident port history in terminal time coordinates. -/
structure Profile (d : ℕ) where
  /-- Regular return: port data as at slot time `slot t`. -/
  j : 𝓡 → Col (VJet d)
  /-- Child's exterior port, as at (parent) slot time `slot t`. -/
  k : 𝓡 → Col (VJet d)

/-- Lab terminal potential for a given port pair history. -/
def Profile.φ (m : Profile d) (t : 𝓡) : AsymptoticVector3 → 𝓡 := veil t (m.j t) (m.k t)

open Match

/-- Slow inputs in terminal time. -/
def slow (y : Slow d) : Profile d :=
  ⟨fun t => y.ret (slot t), fun t => y.emit (psi (slot t))⟩

/-- Extra ports during suffix impulse. -/
def gust (y : Kick d) : Profile d :=
  ⟨fun t => y.ret (slot t), fun t => y.emit (slot t)⟩

/-- Combined slow and fast inputs. -/
def whole (y : Trial d) : Profile d :=
  ⟨(slow y.slow).j + (gust y.fast).j, (slow y.slow).k + (gust y.fast).k⟩

end Incident

namespace Match

/-- Incident potential from slow ports. -/
def Slow.veil (y : Slow d) := (Incident.slow y).φ

/-- Incident potential from extra suffix ports. -/
def Kick.veil (y : Kick d) := (Incident.gust y).φ

/-- Net incident potential from ports. -/
def Trial.veil (y : Trial d) := (Incident.whole y).φ

end Match

/-! ## Ventilation bounds

Spatial estimates for bounding the change of the exterior multipoles
(A17.2).
-/

namespace Readout

def cost (h : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  max ‖h x‖ ‖jacobianWithin Set.univ h x‖

/-- Bounds on incident velocity on a ball in slot coordinates.
Around the moving center the incident needn't
be harmonic; we allow the cutoff extension of the singular input. -/
structure Ventilated (s : 𝓡) (h : AsymptoticVector3 → AsymptoticVector3) : Prop where
  pre : s ≤ 1 → ∀ x, ‖x‖ ≤ scalePowerNorm 0.001 → cost h x ≤ scalePowerNorm (-0.9)
  full : ∀ x, ‖x‖ ≤ scalePowerNorm 0.001 → cost h x ≤ scalePowerNorm 1.4
  energy : ∀ x, ‖x‖ ≤ scalePowerNorm 0.001 →
    ‖x - Slot.center s‖ ^ 3 * cost h x ^ 2 ≤ scalePowerNorm 0.4

end Readout
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

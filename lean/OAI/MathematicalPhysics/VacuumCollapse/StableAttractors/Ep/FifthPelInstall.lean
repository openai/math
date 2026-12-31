module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow

-- internal

/-!
# Installation of elliptic division in the cell solver
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth ER -- internal

/-- Principal coefficients for the elliptic operator (from the
foundation metric). -/
def elQ [Epoch] [Cur] : X 4 → Mat 4 := /-impl-/
  (fun x => (wp (g0 x)).ell)

namespace Cell

-- begin internal

private def rising (t : ℝ) := Real.smoothTransition ((t + 0.6) / 0.3)

private def booth (t : ℝ) := rising t * rising (-t)

/-- Leg value. -/
private def stamp : Zone → ℝ
  | .send _ => 1
  | _ => 0

open Classical in
/-- Profile in an interaction; for a sender, depends on whether
the track was born in a foreign zone. -/
private def profile (z : Zone) (foreign : Prop) : ℝ → ℝ :=
  match z with
  | .send _ => if foreign then rising else fun _ => 1
  | .bus => booth
  | _ => fun _ => 0

section

variable [Epoch] [Cur] (c : Cell)

/-- Normalized interaction time. -/
private def pulse (x : X 4) := (c.clock x - c.center) / cutWidth

/-- A foreign aperture is present. -/
private def sees (x : X 4) : Prop :=
  ∃ p, c.Has p ∧ c.Aperture p 1 x ∧ (flight p 0).zone ≠ c.zone

private def activation (x : X 4) : ℝ :=
  if c.leg = none then profile c.zone (sees c x) (pulse c x)
  else stamp c.zone

end

-- end internal

/-- Activation mask. Used only on bus interactions (near center) and
within senders (away from the incoming cut for a foreign track). -/
def elMask [Epoch] [Cur] : Cell → X 4 → ℝ := /-impl-/
  activation

variable [Epoch] [Cur]

abbrev el (c : Cell) (T : Pel) :=
  T.op elQ c.elMask

abbrev elPi (c : Cell) (T : Pel) {ι : Type*} :=
  T.pi (ι := ι) elQ c.elMask

end Cell

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

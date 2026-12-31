module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel

-- internal

/-!
# Cusp and slot velocity [V] F3 (definitions)

See Kernel for explicit prescriptions. Each tree node gives two columns
to be applied to that node's spatial word on the message. Evaluating the
columns requires only slots and the metric value at the focus (i.e., the
Eulerian metric at its image). Evaluating the velocities requires
spacetime jets there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section
noncomputable section

open Cyl ER
variable {c : Config}

/-- Pair of columns at a tree node. -/
def column (g : Ten ℝ) (s : Slots c) (n : Node c) : Fin 2 → Ten ℝ := /-impl-/
  Kernel.column g s n

/-- Velocity for wave slots. -/
def voiceVel (f : Frozen) (g : TenF) (v : Rates) (t : ℝ) (s : Slots c) : Voices c := /-impl-/
  Kernel.velocity ⟨f.data, g, v, t, s.1⟩ s.2

@[expose] section

/-- Slot velocities. -/
def velocity (f : Frozen) (g : TenF) (v : Rates) (t : ℝ) (s : Slots c) : Slots c :=
  (frameVel (tensor g) v t s.1, voiceVel f g v t s)

/-- Cusp formula applied to given message data. -/
def singular (g : Ten ℝ) (s : Slots c) (data : Word → X 2) : Ten ℝ :=
  ∑ n : Node c, ∑ j, data n.word j • column g s n j

/-- Single pulse (uncut), t is relative time. -/
def shell (g : Ten ℝ) (s : Slots c) (v : Rates) (φ : Profile) (t : ℝ) (x : X 3) : Ten ℝ :=
  singular g s (fun w => pulse c v φ w t x)

/-- Fixed spatial cutoff for the cusp at the focus. -/
def cut (x : X 3) : ℝ := Real.smoothTransition (2 - 20000 * len (x - focus)^2)

/-- Cusp of a schedule (with cutoff). -/
def cusp (g : Ten ℝ) (s : Slots c) (v : Rates) (L : ℝ)
    (φ : Schedule) (t : ℝ) (x : X 3) : Ten ℝ :=
  cut x • singular g s (fun w => message c v L φ w t x)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

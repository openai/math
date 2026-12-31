module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs

/-!
# Types of ends of ordinary Newtonian motion

As in Paper I §1. Lifetime is for **elapsed** time toward the chosen end `s`; thus
the position at elapsed time `t` is `((m.vf d).flow (s.time t) z).1`. We consider the
limit as `t` approaches the lifetime from below (or `atTop` when the lifetime is infinite).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Filter Topology

variable {ι : Type} [Fintype ι] (m : Mass ι) {d : ℕ}

/-- Global existence toward the end with finite mean asymptotic velocities. -/
def Normal (s : Side) (z : Phase ι d) : Prop :=
  z ∈ ordinary ∧ (m.vf d).life s z = ⊤ ∧ ∃ v,
    Tendsto (fun t => t⁻¹ • ((m.vf d).flow (s.time t) z).1) atTop (𝓝 v)

/-- Superhyperbolic. -/
def Super (s : Side) (z : Phase ι d) : Prop :=
  z ∈ ordinary ∧ (m.vf d).life s z = ⊤ ∧
    Tendsto (fun t => diameter ((m.vf d).flow (s.time t) z).1 / t) atTop atTop

/-- Escape to infinity in finite time. -/
def Explosive (s : Side) (z : Phase ι d) : Prop :=
  z ∈ ordinary ∧ (m.vf d).life s z ≠ ⊤ ∧
    Tendsto (fun t => diameter ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) atTop

/-- Finite lifetime with limiting configuration and at least one coincidence. -/
def Collision (s : Side) (z : Phase ι d) : Prop :=
  z ∈ ordinary ∧ (m.vf d).life s z ≠ ⊤ ∧ ∃ q, q ∉ regularConfig ∧
    Tendsto (fun t => ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) (𝓝 q)

def Anomalous (s : Side) (z : Phase ι d) : Prop :=
  m.Super s z ∨ m.Explosive s z

end OAI.MathematicalPhysics.NewtonianGravity.Mass

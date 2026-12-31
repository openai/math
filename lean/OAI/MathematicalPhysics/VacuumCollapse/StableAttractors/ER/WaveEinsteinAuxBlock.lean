module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# X,C feedback compilation (V E1)

Auxiliary accelerations of the Einstein reduction compiled to E2 linear
wave blocks.

In the X wave pass the sensor through J (so reads first jets);
in the C wave take the divergence of the actuator. Also normalize
(both cases; actuator sign is for acceleration RHS).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Wave

abbrev Sensor4 := X 4 → Option (Fin 4) → X 4

namespace Frozen

def JJet (s : Frozen) (g : TenF) (x : X 4)
    (j : Option (Fin 4) → X 4) : Ten ℝ :=
  Raw.J (g x) (grad4 g x) (Raw.z (s.a x)) (j none) (fun k => j (some k))

def xSensor (s : Frozen) (g : TenF) (a : TenF) : Sensor4 :=
  fun x k i => dotProduct (a x) (s.JJet g x (Pi.single k (Pi.single i 1)))

def xAct (g : TenF) (b : VecF) : VecF :=
  fun x => (-normalizer (g x)) • Raw.mv (invTen (g x)) (b x)

def xLF (s : Frozen) (g : TenF) (c : Channel IdS (X 4)) : LF (Fin 4) :=
  ⟨s.xSensor g c.sensor, xAct g c.act⟩

def cSensor (a : VecF) : Sensor4 :=
  fun x => Pi.single none (a x)

def cAct (s : Frozen) (g b : TenF) : VecF :=
  fun x => (2 * normalizer (g x)) • (s.div g b x)

def cLF (s : Frozen) (g : TenF) (c : Channel (Fin 4) (Ten ℝ)) : LF (Fin 4) :=
  ⟨cSensor c.sensor, s.cAct g c.act⟩

end Frozen

/-- Wave block for the gauge equation, including feedback. -/
def Settings.xBlock (s : Settings) (g : TenF) : LinearBlock (Fin 4) :=
  let t := s.law.freeze g
  ⟨t.xWave g, s.gauge.map (t.xLF g)⟩

/-- Wave block for the constraint equation, including feedback. -/
def Settings.cBlock (s : Settings) (g : TenF) : LinearBlock (Fin 4) :=
  let t := s.law.freeze g
  ⟨t.cWave g, s.constraint.map (t.cLF g)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

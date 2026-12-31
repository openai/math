module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs

/-!
# Torus FIR evolution: definitions
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

variable {ι : Type} [Fintype ι]

namespace LF

/-- Acceleration data as forcing on velocity. -/
def load (p : X 4 → ι → ℝ) (r : ℝ) : State ι :=
  (0, fun i => fcr fun x => slice p r x i)

def sense (q : X 4 → Option (Fin 4) → ι → ℝ) (r : ℝ) (x : State ι) : ℂ :=
  (cvol 3)⁻¹ • ∑ j, ∑ i, Torus.pair (x.jet j i) (fcr fun y => slice q r y j i)

/-- Reading from a trajectory. Typically sensor compactly supported inside cell
(no periodization), actuator periodic in space. -/
def reading (f : LF ι) (t u : ℝ) (h : ℝ → State ι) : ℂ :=
  ∫ r in Icc t u, sense f.sensor r (h r)

/-- Single channel hypotheses for torus evolution. The sensor vanishes on
and beyond the cell boundary (closure of its nonzero set could touch). -/
structure TorValid (f : LF ι) (t u s : ℝ) : Prop where
  sensorCont : ContinuousOn f.sensor {x | x 0 ∈ Icc t u}
  sensorSupp (x : X 4) : x 0 ∈ Icc t u → f.sensor x ≠ 0 → x.tail ∈ interior (cube 3)
  actCont : ContinuousOn f.act {x | x 0 ∈ Icc t u}
  actSlices : ∃ C, ∀ r ∈ Icc t u, Torus.Bd (s - 1) (slice f.act r) C
  delay (x y : X 4) : x 0 ∈ Icc t u → f.sensor x ≠ 0 →
    y 0 ∈ Icc t u → f.act y ≠ 0 → x 0 < y 0

end LF

namespace LinearBlock

structure TorValid (b : LinearBlock ι) (t u s : ℝ) : Prop where
  le : t ≤ u
  level : 1 ≤ s
  eqn : b.eqn.Valid .raw (Icc t u) s
  channels : ∀ f ∈ b.channels, f.TorValid t u s

/-- Feedback load. -/
def feed (b : LinearBlock ι) (t u : ℝ) (h : ℝ → State ι) : ℝ → State ι :=
  (b.channels.map fun f => f.reading t u h • LF.load f.act).sum

/-- Forced torus equation including delayed feedback. -/
def Solves (b : LinearBlock ι) (t u : ℝ) (h f : ℝ → State ι) : Prop :=
  b.eqn.Solves .raw (Icc t u) h (f + b.feed t u h)

/-- Run on the block. After the free iterate it suffices to feed back once
per channel. -/
def run (b : LinearBlock ι) (t u : ℝ) (x : State ι) (f : ℝ → State ι) : ℝ → State ι :=
  (fun h => b.eqn.run .raw t x (f + b.feed t u h))^[b.channels.length + 1] 0

end LinearBlock

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

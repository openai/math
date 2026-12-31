module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bands
public import OAI.NumberTheory.Langlands.AdeleModulus
public import Mathlib.Topology.Instances.Matrix

/-!
# Data for toric lag pulses

One physical row per such datum. As the idèle motions change:

* Each exposure's end may move in time, at speed one in its block's positive-log norm.
* The period moves adelically.

Calibration (including removal of any recoverable scalar) and relation to automorphic
data are handled separately. See pulse:times.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

structure BandData (ι κ J E : Type) [Fintype ι] [DecidableEq ι] [Field E] [NumberField E] where
  bands : Bands ι κ J
  lines : Lines ι E
  h : GL ι (Adele ℚ)
  twist : (J → Idele E) →ₜ* GL ι (Adele ℚ)

variable {ι κ J E : Type} [Field E] [NumberField E]

/-- Sign opposite `Idele.time`: here idèles represent **inverse** classes. -/
def clocks (x : J → Idele E) (j : J) : ℝ := -(Idele.time E (x j)).toAdd

namespace BandData

variable [Fintype ι] [DecidableEq ι] (D : BandData ι κ J E) (x : J → Idele E)

def moved : GL ι (Adele ℚ) := D.twist x * D.h

def sheet : Sheet ι κ := D.bands.sheet (clocks x)

end BandData

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

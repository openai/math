module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Fire
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Wires.PeriodSplit
import OAI.NumberTheory.Langlands.Wires.RunningPeriod

/-!
## The period drum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications
open scoped Ac

variable (A : Cloud) [QLinear A.C]

/-- A period endomorphism on a bench. -/
def period {X : A.bench.N} (f : A.bench.Arr X X) (t : ℝ) : Prop :=
  A.center.W.Period f t

def drum (t : ℝ) : Drum A.bench where
  hit f := period A f t
  wl h Y := by exact Wires.Period.wl A.center.R h Y
  wr h Y := by exact Wires.Period.wr A.center.R h Y
  split u p e h := by exact Wires.period_split (W := A.center.W) u p e h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

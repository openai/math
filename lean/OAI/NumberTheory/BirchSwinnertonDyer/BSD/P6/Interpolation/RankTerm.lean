module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set
open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology

open Relative

/-- Calibration at one puncture set, in planar density. -/
def Aligned (B : Basin) (S : Finset Nat.Primes) : Prop :=
  Tendsto (fun z => rankTerm B S z - log ‖z‖) (ap 0) (𝓝 0)

/-- Calibration at every guarded puncture set, in planar density. -/
def Calibrated (B : Basin) : Prop :=
  ∀ ⦃S : Finset Nat.Primes⦄, Guarded S → Aligned B S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

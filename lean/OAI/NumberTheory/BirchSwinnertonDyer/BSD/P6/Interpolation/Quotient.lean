module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Signed

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RelativeGiven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder


theorem relative_quotient {ι : Type*} [Fintype ι] (E : ι → EC ℚ) (n : ι → ℤ)
    (hr : ∑ i, (E i).rank * n i = 0) :
    Extends (fun s => ∏ i, (E i).entireL s ^ n i) (∏ i, ((E i).B : ℂ) ^ n i) :=
  (relative_verified E n (fun i => (E i).peer) hr).extends_of_gap_eq_zero hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

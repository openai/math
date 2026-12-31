module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced

/-!
# A price appointment at one station
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}

namespace Thermo

variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

/-- Paid release at a single task. -/
structure Buoy (o : Thermo t) (S : FieldSetup F)
    (c : Crew K A) (U : UFrame I) (m : A.Records)
    (g : Grant (Worth.Mask S) c.years U m) (τ : Task (Worth.Mask S)) (r : Sweep.Meter) :
    Prop where
  alpine : o.Alpine (fun _ => S.clock.totalDim) c U m g τ
  right : o.Right c U m g τ r

/-- Paid releases at all priced tasks. -/
def Afloat (o : Thermo t) (S : FieldSetup F)
    (c : Crew K A) (U : UFrame I) (m : A.Records)
    (g : Bids (Worth.Mask S) c U m) (r : Sweep.Meter) : Prop :=
  ∀ τ : Task (Worth.Mask S), τ.Priced S → o.Buoy S c U m (g τ) τ r

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

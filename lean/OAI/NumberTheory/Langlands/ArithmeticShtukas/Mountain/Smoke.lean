module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Door
public import OAI.NumberTheory.Langlands.Bulletin
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bid.Erosion
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.LatitudeReserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

/-!
# The eligibility tests on an annual posting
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
open Latitude Clearance Iris

def Task.Wants (S : FieldSetup F) (t : TariffCard) (b : Bid)
    (τ : Task (Worth.Mask S)) (y : ℚ) (ξ : ℝ) : Prop :=
  τ.Priced S ∧ τ.label + b.threshold t * τ.a ≤ y ∧
  ∃ δ ∈ Set.Ioc (0:ℝ) 1, Hill.Narrow δ τ.mask ∧ ξ = b.erosion S.clock.totalDim δ

namespace Thermo

variable [MintLaw] [Probe.PricingAPI]

def Alert (o : Thermo t) (c : Crew K A) (U : UFrame I) (m : A.Records)
    (g : Bids (Worth.Mask S) c U m) (D : Domain S.clock) (b : Bid) (k : Knapsack)
    (home : ℚ → Set (k.X.dial c U o.X m).C.Obj) : Prop :=
  ∀ (τ : Task (Worth.Mask S)) y ξ, τ.Wants S o.card b y ξ →
    (o.gift (k.perch c U t m) (g τ) τ).Door (o.card.bulletin D) home τ y ξ

def Smoke (o : Thermo t) (c : Crew K A) (U : UFrame I) (m : A.Records)
    (g : Bids (Worth.Mask S) c U m) (D : Domain S.clock) (b : Bid) : Prop :=
  ∀ k : Knapsack, k.Sound → o.Alert c U m g D b k (k.X.home c U o.X m)

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

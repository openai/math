module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge

/-!
# A travelling appointment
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

abbrev Kit.home (k : Kit) (c : Crew K A) (U : UFrame I) {f} (x : Beam f) (m : A.Records) :=
  x.home (k.years c) U m

abbrev Kit.rowHome (k : Kit) (d : Crew K B) (π : (W.bind R).Reindex V)
    {f} (x : Beam f) (n : B.Records) :=
  fun i => k.home (d.pull (π.piece i)) (R i) x (n.pull (π.piece i))

def Road.Lodges (a : Road c U m d V n) {f} (x : Beam f) : Prop :=
  ∀ k : Kit, k.Fits → Park (k.dial c U x m) (k.dial d V x n) (a.arr f k)
    (k.home c U x m) (k.home d V x n)

def Voyage.Lodges (v : Voyage c U m d π n) {f} (x : Beam f) : Prop :=
  ∀ k : Kit, k.Fits → Parked (k.crowd d π f n).bup (v.arr f k)
    (k.home c U x m) (k.rowHome d π x n)

namespace Thermo

variable [MintLaw]

/-- An appointment travels along a road. -/
structure Trot (o : Thermo t) (S : FieldSetup F) (a : Road c U m d V n)
    (g : Bids (Worth.Mask S) c U m) (h : Bids (Worth.Mask S) d V n) : Prop where
  x : a.Runs o.X
  y : a.Runs o.Y
  lodgeX : a.Lodges o.X
  lodgeY : a.Lodges o.Y
  walk (τ : Task (Worth.Mask S)) : τ.Priced S → o.Walk a (g τ) (h τ) τ

/-- An appointment travels through to a sample; any priced subdomain can
also be shipped. -/
structure Ride (o : Thermo t) (S : FieldSetup F) (v : Voyage c U m d π n)
    (g : Bids (Worth.Mask S) c U m) (h : RowBids (Worth.Mask S) d π n) : Prop where
  x : v.Runs o.X
  y : v.Runs o.Y
  lodgeX : v.Lodges o.X
  lodgeY : v.Lodges o.Y
  arrives (D) : D ⊆ {τ : Task (Worth.Mask S) | τ.Priced S} → o.Arrives v D g h

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

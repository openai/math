module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Smoke

/-!
# Eligibility carried on a Ride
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

namespace Thermo

variable [MintLaw] [Probe.PricingAPI]
variable {g : Bids (Worth.Mask S) c U m} {h : Bids (Worth.Mask S) d V n}
  {D : Domain S.clock} {b : Bid} {k : Knapsack}
  {home : ℚ → Set (k.X.dial c U o.X m).C.Obj}
  {a : Road c U m d V n} {v : Voyage c U m d π n}

lemma Trot.alert (trot : o.Trot S a g h) {house}
    (s : k.Sound)
    (p : Park (k.X.dial c U o.X m) (k.X.dial d V o.X n) (a.arr t.fx k.X) home house)
    (e : o.Alert d V n h D b k house) :
    o.Alert c U m g D b k home := by
  intro τ y ξ r
  exact (trot.walk τ r.1 k s).door p (e _ _ _ r)

lemma Trot.smoke (trot : o.Trot S a g h)
    (e : o.Smoke d V n h D b) : o.Smoke c U m g D b :=
  fun k s => trot.alert s (trot.lodgeX _ s.x) (e k s)

variable {q : RowBids (Worth.Mask S) d π n}
variable [W.CI] [BUP.Law]

lemma Ride.alert (ride : o.Ride S v g q) {house}
    (s : k.Sound)
    (p : Parked (k.X.crowd d π t.fx n).bup (v.arr t.fx k.X) home house)
    (e : ∀ᶠ i in W.f, o.Alert (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i) D b k
      (house i)) :
    o.Alert c U m g D b k home := by
  intro τ y ξ r
  exact (ride.arrives _ (Set.Subset.refl _) k s).door r.1 p (e.mono fun _ ei => ei _ _ _ r)

lemma Ride.smoke (ride : o.Ride S v g q)
    (e : ∀ᶠ i in W.f, o.Smoke (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i) D b) :
    o.Smoke c U m g D b :=
  fun k s => ride.alert s (ride.lodgeX _ s.x) (e.mono fun _ ei => ei k s)

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

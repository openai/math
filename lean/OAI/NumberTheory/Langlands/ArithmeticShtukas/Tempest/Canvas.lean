module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule

/-!
# Ketch quarters for the vertical capsule

The donor-independent cruises (`southerly`, `easterly`, `westerly`) are for
entering, respectively, as follows:
* from big-stage hull to vertical (long east entry);
* from polar legacy to vertical (thin east entry);
* from polar legacy to north (thin west entry, before turning to small-stage hull).

After reaching vertical we still have one more cruise on the eastward journey,
a reader cruise for each donor (`mate`).

`Trips` states our payout comparison goal at this arrangement,
using a single (but arbitrary) donor.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
  {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev Ship.shipDeck (x : Ship Ω P.op) (s : g.Shop) (U : UFrame I) (v : I → x.View) :
    Ketch.Deck g.costumer ((B.script S P).theme I) U :=
  ⟨x.actors s I, v, fun _ => default⟩

variable {x : Ship Ω P.op} {y : Ship Ω Q.op} {b : U.Branch V}
variable {v : I → x.View} {w : J → y.View}

abbrev Cruise.schooner (d : Cruise x v y w b) (s : g.Shop) :
    Ketch.Cruise (x.shipDeck s U v) b (y.shipDeck s V w) :=
  ⟨d.tour s⟩

theorem Cruise.Fair.sails {d : Cruise x v y w b} {s : g.Shop}
    (h : d.Fair s) : (d.schooner s).Open :=
  h.mono fun _ a => a.avail

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter
open Ketch
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {Y : UFrame I} {V : UFrame J}
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
variable {hs : h.size < g.d.N} (c : Cumulus W S h hs)

abbrev big (_c : Cumulus W S h hs) := hull W S (h.next hs)
abbrev small (_c : Cumulus W S h hs) := hull W S h

abbrev buoy : Buoy c.big :=
  ⟨c.d.vert.actor W.shop, id⟩

abbrev topper : Skipper W S (h.next hs) :=
  ⟨c.d.north.tailor, ()⟩

abbrev turn (V : UFrame J) : WestPath c.small (c.topper.deck V) (.id V) :=
  Bend.west c.k V

variable {M : Type} {R : UFrame M}
variable (v : Voyage Y V) (w : Winter Y V R)

abbrev pole (R : UFrame M) : Skipper W S (h.next hs) :=
  ⟨(c.d.polar R).tailor, ()⟩

abbrev southerly : Dock (c.big.deck Y) c.buoy v :=
  (c.d.ferryRise v.b v.d).cruise.schooner W.shop

abbrev easterly : Dock ((c.pole R).deck Y) c.buoy w.voyage :=
  (c.d.ferryDive R w.b w.voyage.d w.σ).cruise.schooner W.shop

abbrev westerly : Ketch.Cruise ((c.pole R).deck Y)
    (w.voyage.morning c.U) (c.topper.deck _) :=
  (c.d.ferryPick R (w.voyage.morning c.U) w.move).cruise.schooner W.shop

abbrev heel : WestPath c.small ((c.pole R).deck Y) (w.voyage.morning c.U) :=
  (c.westerly w).helix.trans (c.turn _)

variable (d : Chandler W) (a : d.d.p ∉ S)

abbrev receiptYears (v : Voyage Y V) :=
  Service.tail (Vice.path d.d.p (px h hs) V c.U v.ν)

abbrev receiptBook (v : Voyage Y V) :
    Vice.Book (h.next hs) c.Ang d.d.p (Rush.StageIdx (Vice.Ix (h.next hs) c.Ang d.d.p J)) :=
  (Vice.logbook v.ν).pull Sigma.fst

abbrev receiptWidth (v : Voyage Y V) :
    Rush.StageIdx (Vice.Ix (h.next hs) c.Ang d.d.p J) → Multiplier :=
  Vice.width v.d v.ν ∘ Sigma.fst

abbrev reading (v : Voyage Y V) :=
  c.read d.d d.away a (c.receiptBook d v) (c.receiptYears d v) v.d (c.receiptWidth d v)

abbrev mate : Mate d.haven c.buoy (px h hs) (py h hs) c.U where
  reader := c.reader d.d d.away a
  cruise v := (c.reading d a v).schooner W.shop

/-- Single-donor comparison outcome at this capsule arrangement. -/
structure Trips : Prop where
  bump {I J : Type} {Y : UFrame I} {V : UFrame J}
      (v : Voyage Y V) {m} (long : v.Long m) :
    (c.mate d a).Bump (d.ride S (h.next hs)) (c.southerly v)
  brush {I J M : Type} {Y : UFrame I} {V : UFrame J} {R : UFrame M}
      (w : Winter Y V R) (thin : w.Thin) :
    (c.mate d a).Brush (d.ride S h) Fin.castSucc (c.easterly w) (c.heel w)

variable {c}

lemma Capsule.received (hc : c.Capsule) (v : Voyage Y V) :
    c.Receipt d.d d.away a (c.receiptBook d v) (c.receiptYears d v) v.d (c.receiptWidth d v) :=
  hc.receipt d.d d.away a ((Vice.timing d.d.p (px h hs) V c.U v.d v.ν).post (.left _ _))

lemma Capsule.open_cruise (hc : c.Capsule) (v : Voyage Y V) :
    ((c.mate d a).cruise v).Open :=
  (hc.received d a v).fare.fair.sails

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Rudder

/-!
# Through dispatch

Produce hit certificates for eastward voyages in both cases.
Through the receipt we have the row hypothesis of Feedback.
Thus, at each ultimate year, the composite trip takes cuts
to the replies. In the thin case replies are at the cuts given
by polar pickup, selected at precisely the angle of those years
and the month of the intermediate year.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter
open Ketch
open scoped Ac

private lemma revise {L : Type} {T : L → Sort*} {r : (∀ l, T l) → Prop}
    {x y : ∀ l, T l} (hx : r x) (e : ∀ l, x l = y l) : r y :=
  (funext e) ▸ hx

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {Y : UFrame I} {V : UFrame J}
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
variable {hs : h.size < g.d.N} (c : Cumulus W S h hs)

open Chandler

variable (d : Chandler W) (ha : d.d.p ∉ S) (v : Voyage Y V)
variable {M : Type} {R : UFrame M} (w : Winter Y V R)

/-- Raw reply on the voyage. -/
abbrev gust (j : Vice.Ix (h.next hs) c.Ang d.d.p J) {X} (x : c.d.G.sys.pred X) :=
  c.answer d.d d.away ha (VTraj.lag j) (VTraj.z j)
    (Cloud.normalize (Vice.width v.d v.ν j)) x

abbrev raise :
    d.Call (S := S) v c.U (px h hs) (py h hs) :=
  fun j _ x => c.gust d ha v j x

abbrev lower :
    d.Reply (S := S) hs w c.U :=
  fun j _ x => c.gust d ha w.voyage j (c.d.t.inc.sb x)

variable {c}

lemma Capsule.rise_hit (a : c.Capsule) :
    d.Hits (coach W S (h.next hs)) (d.outbound v c.U (px h hs) (py h hs))
      (volley W S (h.next hs)) (fun _ => ())
      ((c.mate d ha).handle v (c.southerly v)) (c.raise d ha v) := by
  refine Eventually.of_forall fun i _ x =>
    ⟨_, Volley.pick (W.gdress S (h.next hs)) W.seed W.test x, ?_⟩
  have row := (a.received d ha v).row
  have raw := Harbor.Broadcast.servo_rise W.shop a.register.ready v.b (i := i)
    (Eventually.of_forall row) x
  refine revise raw fun j => ?_
  exact c.reply d.d d.away ha (c.receiptBook d v) j (realView (c.receiptWidth d v) j) x

lemma Capsule.dive_hit (a : c.Capsule) :
    d.Hits (c.pole R) (d.inbound hs w c.U)
      (c.rudder R) (d.dusk hs w)
      (arrival (c.mate d ha) (c.easterly w)) (c.lower d ha w) := by
  refine Eventually.of_forall fun i _ x => ?_
  obtain ⟨q, hq⟩ := (a.fuel (R := R)).valid.lifts x
  refine ⟨q, hq, ?_⟩
  have row := (a.received d ha w.voyage).row
  have raw := Harbor.Broadcast.servo_dive W.shop a.register.ready w.b (i := i)
    (Eventually.of_forall row) w.σ hq
  refine revise raw fun j => ?_
  exact c.reply d.d d.away ha (c.receiptBook d w.voyage) j
    (realView (c.receiptWidth d w.voyage) j) (c.d.t.inc.sb (q (d.dusk hs w j.1)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

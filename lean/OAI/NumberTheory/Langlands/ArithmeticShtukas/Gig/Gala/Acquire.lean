module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Concert
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Wide

/-!
# Acquire on a horizontal offer

Given the appointment collects, widen as needed, go to its actual
ticket, take a high episode play. This issues the invoice: the
station safely pays a root score.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Cuisine Tide Stereo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {P : Seat W X U}
  {O : Office (fun _ => X) (W.o p e) l a U V}
  {w : J → ℝ} {u : Tune l a} {j : ℚ}
  {fee : PIT.Qty → ℝ}

variable (g : Gala W D)
include g


lemma seated_play (h : P.Hosts O w) (k : P.Patron O D u j fee) (c : P.offers O u j) :
    ∃ r, P.claimHigh O u j fee r := by
  let := g.solver
  let := g.rank
  have bro := k.broker g.agency g.shoulder h.seated h.opens.works c
  obtain ⟨n, t⟩ := g.admits h
  obtain ⟨r', play⟩ := (g.troupe h k).plays (g.open_ticket h k t)
  have sale := h.buy (j := j) k.cred t g.movie.beacon play.engages bro
  exact play.toDraw.pull (h := h.plug k.cred t) (μ := fee)
    (g.reserveHigh h.seated k) (h.journey_air k.cred t)
    (fun x _ => k.normal x) sale.2 sale.1

theorem acquireHigh (b : P.Backs O) (k : P.Patron O D u j fee) (c : P.offers O u j) :
    ∃ r, P.claimHigh O u j fee r :=
  g.seated_play (O := O.extend (wide V)) (b.hosts (far V)) (k.extend _) c

/-- Primary offer pays the low threshold itself. -/
theorem acquire (b : P.Backs O) (k : P.Patron O D u j fee) (prim : u.hi = (u.card.g : ℝ))
    (c : P.offers O u j) :
    ∃ r, P.claim O u j fee r := by
  have e : u.strait j = u.high j := by
    unfold Tune.strait Tune.high
    rw [prim]
  unfold Seat.claim
  rw [e]
  exact g.acquireHigh b k c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

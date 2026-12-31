module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Tickets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion

/-!
# Advertising the whole episode

From a claim issued at the lower threshold, any width booth
gets low plays. The payment is accepted via even higher
redemption, not necessarily a primary threshold.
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

variable (h : P.Hosts O w) (k : P.Patron O D u j fee)
  {σ τ : Strait u.pair} {r : P.sheets}
include h k

theorem wholeTo
    (c : P.claimTo O u j (u.strait j) τ fee r)
    (hi : (u.high j).Covers τ) :
    (P.ep O w).Whole (hut W l (g.pol k.strong e)) u j := by
  let := g.solver
  obtain ⟨n, t⟩ := g.admits h
  have showtime := g.troupe h k
  have it := g.open_ticket h k t
  obtain ⟨r', play⟩ := showtime.plays it
  suffices ∃ q, (P.ep O w).Low (hut W l (g.pol k.strong e)) u j n q by
    obtain ⟨_,q⟩ := this
    intro _ _ nextOpen
    exact showtime.spreads it q nextOpen
  exact c.toDraw.reach (h := h.plug k.cred t) play (k.cred.sky.covers k.pos) hi
    (h.journey_air k.cred t) (fun x _ => k.normal x)
    (g.ticket h k t c (play.engages.mono hi))

theorem whole
    (c : P.claim O u j fee r) :
    (P.ep O w).Whole (hut W l (g.pol k.strong e)) u j :=
  g.wholeTo h k c (fun _ => id)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

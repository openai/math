module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Eardrum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.SocketWalk

/-!
# Airborne relay of a pose receipt at horizontal appointments
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor
open Choreo Gig

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {L : Daylight S}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {X : WireSys W.bg.N} {P : Seat W X U}
  {O : Office (fun _ => X) (W.o p e) l a U V}
  {u : Tune l a} {j : ℚ} {fee : PIT.Qty → ℝ}
  {D : Face}

private lemma chime (g : Gala W L) (b : P.Backs O)
    (k : P.Patron O L u j fee) (le : D ⊆ u.pair.face) (r : (P.career D).Runs) :
    Chime O.run (P.career u.pair.face) D := by
  let := g.agency.sprint
  have bill := k.cred.checkout k.pos
  intro t v
  have paid := bill.calibrate (o := W.o p e) (K := P.career D)
    b.seated.under b.seated.fueled b.seated.ok (le.trans bill.subset) v.focal
  exact ⟨(P.career D).stipend t.toSticker, _, b.opens.works, pow_pos bill.pos D.slots.card,
    (r.pos t.toSticker v.focal).mono fun _ h => div_pos h.1 h.2, paid⟩

variable {Y : WireSys W.bg.N} {b : U.Branch V} {f : Couture.Route I J X Y}
  {Q : Seat W Y V} {r : Mission.Run (fun _ : J => Y) (W.o p e) l (fun _ => a)}
  {z : Origin l a} {i : ℕ} {B : Bay D} {pose : Origin.Pose l}

public theorem fly (g : Gala W L) (pays : P.Backs O)
    (k : P.Patron O L u j fee) (ne : D.Nonempty) (le : D ⊆ u.pair.face)
    (s : Q.Seated) (deck : Q.deck.Covers D)
    (done : W.hall.Done P.dress b (fun _ => Q.look) f)
    {v : ℝ}
    (air : (W.hall.shift P.dress b (fun _ => Q.look) f).Air
      P.buttons Q.buttons (Seat.dim S) D P.m Q.m v)
    (pact : Pact D b (f.drop b) O.run r) (works : r.Works V)
    {R R'} (h : z.Lit (P.career u.pair.face) O.run i B pose R)
    (h' : z.Lit (Q.career u.pair.face) r i B pose R')
    (plug : ((W.hall.shift P.dress b (fun _ => Q.look) f).calendar.harbor D P.m Q.m).Plugged) :
    Cross plug B.Wide R R' := by
  let := g.stage
  let := g.rank
  let := g.solver
  have cover : P.deck.Covers D := fun a ha => le.trans (k.cred.covers a ha)
  have c : Channel (P.career u.pair.face) (Q.career u.pair.face)
      (W.hall.shift P.dress b (fun _ => Q.look) f).calendar (f.drop b) D :=
    ⟨⟨_,_,_, pays.seated.primed g.ready ne cover, s.primed g.ready ne deck,
        air_match air, air.ignited.replicate⟩,
      pays.seated.runs g.ready ne cover, s.runs g.ready ne deck, done_step done air⟩
  change Cross c.plug B.Wide R R'
  exact c.cross g.movie.lamp
    (c.relay pact pays.opens.works works (chime g pays k le c.left)) h h'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

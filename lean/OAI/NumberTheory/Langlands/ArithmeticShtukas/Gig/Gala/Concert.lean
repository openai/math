module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Wallet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Broadcast

/-!
# Stage and reserve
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

lemma reserveHigh (s : P.Seated) (k : P.Patron O D u j fee) :
    Reserve (P.series u.pair) P.buttons (Seat.dim S) (u.high j) (u.high j) where
  face := rfl
  ready := (k.ready g.shoulder s).1
  lo := k.cred.sky.sound_high k.pos
  hi := k.cred.sky.sound_high k.pos
  covers := fun _ => id

lemma admits (h : P.Hosts O w) : ∃ n, P.Admits O w n :=
  letI := g.cable
  h.admits

variable (h : P.Hosts O w) (k : P.Patron O D u j fee)
include h k

lemma troupe :
    (P.ep O w).Troupe (hut W l (g.pol k.strong e)) u j :=
  g.scala k.strong e l (h.onAir k.cred) k.pos

lemma open_ticket {n} (t : P.Admits O w n) :
    (P.ep O w).Open (hut W l (g.pol k.strong e)).rush u (P.arrived O) n :=
  h.open_ticket k.cred t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

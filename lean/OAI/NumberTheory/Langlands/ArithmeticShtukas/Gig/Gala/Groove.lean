module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Tickets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion

/-!
# Crossing on any ticket

Once the episode is whole, no uniform choice of plays is needed for the
ticket leg: pay whichever low play is convenient. Likewise a high claim
pays any high play.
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

theorem crossTo (c : P.claimTo O u j σ τ fee r) (hi : (u.high j).Covers τ)
    {n} (t : P.Admits O w n)
    {q} (play : (hut W l (g.pol k.strong e)).Playing (Rush.stage V)
      (P.ep O w).width n u j (P.ep O w).terrain (P.ep O w).t σ q) :
    Cross (h.plug k.cred t) σ.Wide r q := by
  let := g.solver
  have played := play.mono c.hi hi
  intro _ _ _ _ _ _ _ s
  exact c.toDraw.lens (h := h.plug k.cred t) played.toDraw
    (h.journey_air k.cred t) (g.ticket h k t c played.engages) s

theorem cross (c : P.claim O u j fee r)
    {n} (t : P.Admits O w n)
    {q} (play : (P.ep O w).Low (hut W l (g.pol k.strong e)) u j n q) :
    Cross (h.plug k.cred t) (u.strait j).Wide r q :=
  g.crossTo h k c (fun _ => id) t play

theorem crossHigh (c : P.claimHigh O u j fee r)
    {n} (t : P.Admits O w n)
    {q} (play : (P.ep O w).High (hut W l (g.pol k.strong e)) u j n q) :
    Cross (h.plug k.cred t) (u.high j).Wide r q :=
  g.crossTo h k c (fun _ => id) t play

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

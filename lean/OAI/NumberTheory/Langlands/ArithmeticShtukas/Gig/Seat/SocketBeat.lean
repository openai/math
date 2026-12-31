module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.SocketWalk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Purchaser
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live.SocketHold

/-!
# Buying comparison G→actual

Selling career is at the episode studio, horizontally fixed by the
booking. Buyer→seller is a step with a passive specialization at
each year, oscillating with mission arranged to shadow that
specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Rush

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)
    (O : Office (fun _ => X) (W.o p e) l a U V)
    (w : J → ℝ)

open Stereo

abbrev seller (W : Palace S) (e : (W.B.prime p).Eval)
    (V : UFrame J) (w : J → ℝ) :=
  lookCareer W.hall (stage V) (W.poster p e ∘ w ∘ Sigma.fst)

abbrev lens (f : Face) :=
  (P.journey O w).calendar.harbor f P.m

abbrev passive :=
  let R := O.extend (stageStep V)
  R.p.drop R.b

variable {P O w}

open WireSys

lemma Hosts.escrow (h : P.Hosts O w) (f : Face) :
    Escrow f (staged O.b) (passive O) O.run (O.T ∘ Sigma.fst) :=
  (h.opens.live.extend (stageStep V)).escrow f

variable [RankQuotients.{0}]

lemma Hosts.step (h : P.Hosts O w) {n} (t : P.Admits O w n)
    {f : Face} (ne : f.Nonempty) (c : P.deck.Covers f) :
    Stereo.Step (P.career f) (seller W e V w f n)
      (P.lens O w f n) (passive O) :=
  done_step h.performance.done (h.air t ne c)

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

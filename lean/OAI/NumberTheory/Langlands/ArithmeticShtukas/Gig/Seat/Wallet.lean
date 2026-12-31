module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.SocketBeat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon

/-!
# Wallet high crossing

Buyer and seller years through an admitted ticket. Annual stickers
reconcile at high.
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

open Stereo Choreo Cuisine.Tide WireSys
variable (u : Tune l a) (j : ℚ)

abbrev paid :=
  (P.series u.pair).Resonates (O.meeting u j) (u.high j).Wide (O.bill u j)

abbrev invoice := (P.series u.pair).invoice (O.meeting u j)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] [Serre.Available] in
lemma square {t : Twin} (h : t.Good) (x : ℝ) :
    slotScale x t.face = x ^ 2 := by
  simp [slotScale,h.slots,h.ne,sq]

variable {P O w u j} {D : Daylight S}
variable (h : P.Hosts O w) (cred : P.Credential O D u)
  {n} (t : P.Admits O w n)
include h cred t

lemma Hosts.journey_air :
    (P.journey O w).Air P.buttons ((dials W e l).finalButtons w)
      (dim S) u.pair.face P.m n (O.q^2) := by
  rw [← square cred.sky.pair]
  exact h.air t ⟨_,u.left_mem⟩ cred.covers

lemma Hosts.plug : (P.lens O w u.pair.face n).Plugged :=
  air_plug (h.journey_air cred t)

variable [RankQuotients.{0}]

lemma Hosts.buy (b : Beacon W.shop)
    {s} {f : (seller W e V w u.pair.face n).Film s} {ν y}
    (eSell : (seller W e V w u.pair.face n).Engages
      (O.T ∘ Sigma.fst) (u.dial j).b f (u.high j).Wide ν y)
    (eBuy : P.brokers O u j) :
    Sails (h.plug cred t) (u.high j).Wide (P.invoice O u j) y ∧
    P.paid O u j (P.invoice O u j) := by
  have step := h.step t ⟨_,u.left_mem⟩ cred.covers
  have q := b.actual step eBuy eSell (h.escrow _)
  exact ⟨q.1,q.2 (step.escapes rfl)⟩

lemma Hosts.bought (b : Beacon W.shop)
    {s} {f : (seller W e V w u.pair.face n).Film s} {ν y}
    (eSell : (seller W e V w u.pair.face n).Engages
      (O.T ∘ Sigma.fst) (u.dial j).b f (u.high j).Wide ν y)
    {x} (eBuy : P.paid O u j x) :
    Sails (h.plug cred t) (u.high j).Wide x y :=
  eBuy.sail (L := seller W e V w u.pair.face n) (h.buy (j := j) cred t b eSell eBuy.toBroker).1

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

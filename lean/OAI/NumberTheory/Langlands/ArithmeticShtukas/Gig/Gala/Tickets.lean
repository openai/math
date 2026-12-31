module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Concert

/-!
# Ticket redemption even above threshold

A secondary appointment can turn on even higher than the dial's
upper mark. The claim pays any episode play there. Here the
ticket engagement needn't yet come from such an episode.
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

lemma ticket {n} (t : P.Admits O w n)
    (c : P.claimTo O u j σ τ fee r)
    {s} {f : (Seat.seller W e V w u.pair.face n).Film s} {ν y}
    (m : (Seat.seller W e V w u.pair.face n).Engages
      (O.T ∘ Sigma.fst) (u.dial j).b f τ.Wide ν y) :
    Sails (h.plug k.cred t) τ.Wide (ink (P.series u.pair) r) y := by
  let := g.rank
  have step := h.step t ⟨_,u.left_mem⟩ k.cred.covers
  have q := g.movie.beacon.actual step c.broker m (h.escrow _)
  exact c.resonates.sail (L := Seat.seller W e V w u.pair.face n) q.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

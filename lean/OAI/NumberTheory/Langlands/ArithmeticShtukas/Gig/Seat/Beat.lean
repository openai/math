module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance

/-!
# Horizontal entry beat

The placing side of a receipt: width deployment, independent of
weather, palette, aperture and dues. A backer can stage performances
through any width extension.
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

structure Backs : Prop where
  seated : P.Seated
  opens : O.Opens
  encore : P.Encore e O.b O.T O.p O.q

structure Hosts : Prop where
  seated : P.Seated
  opens : O.Opens
  performance : P.Performance e O.b O.T w O.p O.q

abbrev journey := P.showtime e O.b w O.p
abbrev arrived := proceed P.deck (staged O.b)
abbrev Admits := P.Ticket e O.b O.T w O.p

variable {P O w}

lemma Backs.hosts (h : P.Backs O) {L : Type} {Z : UFrame L}
    {c : V.Branch Z} {w : L → ℝ} (f : c.Far w) : P.Hosts (O.extend c) w :=
  ⟨h.seated,h.opens.extend _,h.encore _ f⟩

lemma Hosts.admits [CableKit] (h : P.Hosts O w) : ∃ n, P.Admits O w n :=
  h.performance.ticket h.seated

lemma Hosts.air (h : P.Hosts O w) {n} (k : P.Admits O w n)
    {f : Face} (ne : f.Nonempty) (c : P.deck.Covers f) :
    (P.journey O w).Air P.buttons ((dials W e l).finalButtons w)
      (fun _ => S.clock.totalDim) f P.m n (slotScale O.q f) :=
  h.performance.air h.seated k ne c

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

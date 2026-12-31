module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Credential
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Agency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Purchaser

/-!
# Funding from a weather credential

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Oasis Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)
    (O : Office (fun _ => X) (W.o p e) l a U V)
    (D : Daylight S) (u : Tune l a) (j : ℚ) (fee : PIT.Qty → ℝ)

structure Patron : Prop where
  strong : S.Strong p
  cred : P.Credential O D u
  pos : 0 < j
  normal : O.Normal u j fee

variable {P O D u j fee}

lemma Patron.extend
    (h : P.Patron O D u j fee)
    {L : Type} {Z : UFrame L} (c : V.Branch Z) :
    P.Patron (O.extend c) D u j fee :=
  ⟨h.strong,h.cred.extend c,h.pos,h.normal⟩

lemma Credential.patron (h : P.Credential O D u)
    (hp : S.Strong p) (pos : 0 < j) :
    P.Patron O D u j (O.fee u j) :=
  ⟨hp,h,pos,O.normal_fee u j h.pos⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

lemma Credential.funds (h : P.Credential O D u) (s : P.Seated)
    (a : Agency W.toAtrium D) (hp : S.Strong p)
    (pos : 0 < j) :
    (P.career u.pair.face).Funded (O.meeting u j) D P.deck.epoch u.n
      (u.dial j).High (O.bill u j) :=
  a.fund hp (h.checkout pos) s.under h.covers s.fueled s.ok rfl

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

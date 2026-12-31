module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat

/-!
# Weather credential for a horizontal booking

Transportable role condition for a given era appointment:
deck covers the palette, tune eligible through the office.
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

structure Credential (D : Daylight S) (u : Tune l a) : Prop
    extends Breeze D u P.deck P.f P.sched (pitch U O.run) O.run.site O.t O.q where
  covers : P.deck.Covers u.pair.face

variable {P O} {D : Daylight S} {u : Tune l a}

lemma Credential.extend (h : P.Credential O D u)
    {L : Type} {Z : UFrame L} (c : V.Branch Z) :
    P.Credential (O.extend c) D u :=
  ⟨h.toBreeze,h.covers⟩

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-! # Meeting at the box office -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Supply Oasis Choreo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}

variable {B : Backdrop} [GenericKit.{0}] {X : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

namespace Office
variable (O : Office X o l a U V) (u : Tune l a) (j : ℚ)

def meeting : Stereo.Meeting S X :=
  ⟨o,l,a,O.run,(u.dial j).b⟩

abbrev bill := (u.dial j).price O.t

def fee (x : PIT.Qty) := O.bill u j x / O.q^2

def Normal (rate : PIT.Qty → ℝ) : Prop :=
  ∀ x, O.bill u j x = O.q^2 * rate x

lemma normal_fee (h : 0 < O.q) : O.Normal u j (O.fee u j) := fun _ =>
  (mul_div_cancel₀ _ (pow_pos h 2).ne').symm

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

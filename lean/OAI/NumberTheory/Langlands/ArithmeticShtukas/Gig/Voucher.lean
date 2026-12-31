module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder

/-!
# Patron wallet

Era offers at high width. On condition that any possible meeting
request can be filled, the career acts as broker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Stereo Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {D : Daylight S}

section
variable {B : Backdrop} {X : I → WireSys B.N}
  {G : Foundry B S} {L : G.Shop} {K : Career L U X}

lemma funded_audit (h : K.Runs)
    {M : Meeting S X} {E n wide μ} (pay : K.Funded M D E n wide μ)
    (works : M.run.Works U) :
    K.Audited M wide μ := by
  intro t c
  obtain ⟨r,pos,s⟩ := (pay t c).pays
  have ok := (h.pos t c.2).mono fun _ i => div_pos i.1 i.2
  exact ⟨r,⟨works,pos,ok,s⟩,(pay t c).crown.redeemed⟩

end

variable [HaveSun] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)
    (O : Office (fun _ => X) (W.o p e) l a U V)
    (u : Tune l a) (j : ℚ)

abbrev offers : Prop :=
  (P.series u.pair).Collects (O.meeting u j) (u.high j).Wide

abbrev brokers : Prop :=
  (P.series u.pair).Broker (O.meeting u j) (u.high j).Wide (O.bill u j)

variable {P O u j} {fee : PIT.Qty → ℝ}

omit [VelocityKit] [Serre.Available] in
lemma Patron.ready (k : P.Patron O D u j fee)
    (t : Shoulder W) (s : P.Seated) :
    P.tidal u.pair ∧ (P.series u.pair).Runs :=
  t.ready s k.cred.sky.pair k.cred.covers

lemma Patron.audited (k : P.Patron O D u j fee)
    (b : Agency W.toAtrium D) (t : Shoulder W)
    (s : P.Seated) (works : O.run.Works U) :
    (P.series u.pair).Audited (O.meeting u j) (u.high j).Wide (O.bill u j) :=
  funded_audit (k.ready t s).2
    ((k.cred.funds s b k.strong k.pos).mono fun _ e =>
      ((Tune.high_wide_iff k.cred.sky.pair ..).mp e).2)
    works

lemma Patron.broker (k : P.Patron O D u j fee)
    (b : Agency W.toAtrium D) (t : Shoulder W)
    (s : P.Seated) (works : O.run.Works U) (c : P.offers O u j) :
    P.brokers O u j :=
  ⟨(k.ready t s).2,k.audited b t s works,c⟩

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

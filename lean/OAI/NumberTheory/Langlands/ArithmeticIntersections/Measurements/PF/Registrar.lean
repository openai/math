module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Placement

/-!
# Settlements of accounts

A settlement prescribes a play at a support position, its other
configurations at measured primes and budgets. Its funding
potential in the generic scene is priced in the palette inverse to
the rate, by the product formula for directed prices.

Interfaces:

* `ClearingTheorem`: for any station a regulator exists, allowing
  draws by settlement. It has some properties for background plays.
* `Registrar`: a regulator allowing draws by
  *neutral* settlements (`FundingRule`) has literal matrix transfer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral

variable {B : Base} {N L : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

def Account.tint (r : Account) : ℝ≥0 := (r.rate⁻¹).toNNReal

/-- Integrality of the rendered entries at one prime. -/
def IntegralAt (x : Play B N L) (p : Nat.Primes) : Prop :=
  ∀ l i, (B.prime p).HasBound (atPlace (post B p) (x.f l i)) 0

/-- Neutral ports. -/
def Neutral (x : Play B N L) : Prop :=
  x.A.Good Bundle.Neutral ∧ x.B.Good Bundle.Neutral

/-- Coupon-settlement of one account. `D` budgets entries and
`b` records the measured splits. We keep all twists per *tag*,
common across alphabet labels. -/
structure Settlement (X : Roster B N) (r : Account) (L : Type) where
  A : Ports (arena B)
  C : Ports (arena B)
  I : Type
  [finite : Finite I]
  S : Type
  F : Tensor.Format S I
  a : S → Apt N
  f : L → I → Mor A.obj C.obj
  z : Config A.pos C.pos S I
  x : Nat.Primes → Config A.pos C.pos S I
  D : I → B.R.Twist
  b : I → Nat.Primes → ℝ
  legal : Legal (C := arena B) Bundle.BoundedSlopes
    (A.retime z.tin) (C.retime z.tout) F z.score f
  measured (p) : p ∈ r.E → Legal (C := (B.prime p).L) Bundle.BoundedSlopes
    (A.retime (x p).tin) (C.retime (x p).tout) F (x p).score
    (fun l i => atPlace (post B p) (f l i))
  layout : r.rate • z.layout = ∑ p ∈ r.E, (x p).layout
  symmetric : F.Symmetric D
  budget (l i) : Bundle.Budget A.obj C.obj (f l i).val (D i)
  bounded (i) : ∃ e, 0 ≤ e ∧ D i ≤ e
  split (i) : ∀ p ∈ r.E, (D i).Split (B.prime p) (b i p)
  fees (i) :
    r.rate * z.score i + X.f.m * ((D i).deg - ∑ p ∈ r.E, b i p) ≤
    ∑ p ∈ r.E, (x p).score i

attribute [instance] Settlement.finite

namespace Settlement

variable (d : Settlement X r L)

abbrev play : Play B N L :=
  ⟨d.A.retime d.z.tin, d.C.retime d.z.tout, d.z.format d.F d.a,
    d.z.score, d.f, { d.legal with scores := d.legal.scores.map _ }⟩

/-- Support-side funding potential (generic). -/
def voucher [Finite L] := X.generic.ofTrial (d.play.paint r.tint)

/-- Measured-side expense, used at primes in the account. -/
def payment [Finite L] (S : Station X) : S.samples.Pack L :=
  fun p i => (X.localD p i).token (d.A.retime (d.x p).tin) (d.C.retime (d.x p).tout)
    ((d.x p).format d.F d.a) (d.x p).score
    (fun l j => atPlace (post B p) (d.f l j))

end Settlement

abbrev Station.framed (S : Station X) : Framed X.f N :=
  ⟨fun p => X.world p, S.fixed, X.embed, X.μ⟩

/-- Sufficient for literal transfer. -/
structure FundingRule (S : Station X) (R : Regulator S.samples) : Prop where
  neutral {L : Type} [Finite L] {r : Account} (d : Settlement X r L) (p : Nat.Primes) :
    Neutral d.play → IntegralAt d.play p →
    S.render d.play p ≤ R.draw r (d.payment S) p

structure Clearing (S : Station X) (R : Regulator S.samples) : Prop
    extends FundingRule S R where
  settle {L : Type} [Finite L] {r : Account} (d : Settlement X r L)
      (x : Play B N L) (p : Nat.Primes) :
    IntegralAt x p → X.generic.ofTrial (x.paint 0) ≤ d.voucher →
    S.render x p ≤ R.draw r (d.payment S) p
  background {L : Type} [Finite L] (x : Play B N L) :
    x.Integral → R.Background (S.play x)
  link {L : Type} [Finite L] {Z : ℝ} (x y : Play B N L) :
    0 < Z → x.Integral → y.Integral →
    X.generic.ofTrial (x.paint 0) ≤ X.generic.ofTrial (y.paint (Z⁻¹).toNNReal) →
    R.Link Z (S.play x) (S.play y)
  price {L : Type} [Finite L] (x : Play B N L) :
    x.Integral →
    S.samples.price (S.render x) = (X.generic.ofTrial (x.paint 0)).price

class ClearingTheorem : Prop where
  clearing {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    {X : Roster B N} (S : Station X) :
    ∃ R : Regulator S.samples, R.Law ∧ Clearing S R

class Registrar : Prop where
  transfer {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    {X : Roster B N} {S : Station X} {R : Regulator S.samples} [R.Law] :
    FundingRule S R → Transfer S.framed R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

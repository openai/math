module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Claim


/-!
# Year purchase and the counter pledge

A `Sale` offers, for each address and cost:
* a (through) spigot on the ambient of the positive book;
* a cost coupon in that ambient (at locker height).

For horizontal motion we want a closely predictable coupon.
This allows comparing live annual panels of various shots.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open PIT Supply Emission Lander
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {σ : Type} {O : Pillar.Orchard σ}

abbrev Addr (r : Tray) (A : Tokens) := (r.base A).withZoom r.badgeZoom

abbrev purchaseWire {N : Ac.{0}} [Tensor N] (g : Foundry B S) (v : TFun B.N.op N)
    (w : Sigils) := v (g.lib.v w)

structure Gift (l : Gear) (X : l.N) where
  sp : Spigot X
  clip : l.c.Cut X

abbrev Sale (O : Pillar.Orchard σ) (g : Foundry B S)
    (l : Gear) (v : TFun B.N.op l.N) :=
  O.Fee → (w : Sigils) → Gift l (purchaseWire g v w)

abbrev Cabinet (r : Run g.costumer T) (O : Pillar.Orchard σ) :=
  ∀ i, Sale O g (r.locker i).gear (r.actor i).wire

variable {r : Run g.costumer T}

namespace Cabinet

variable (c : Cabinet r O) (m : T.Records)

/-- Voucher-down-the-chute; uses an ambient spigot. -/
def give (a : O.Fee) (i : I) (A : Tokens) : Spigot ((r.years.machine m).V i A) :=
  (c i a (Addr (m i).tray A)).sp.post ((r.actor i).bill (m i) A)

def tickets (a : O.Fee) : Period.Claim (r.years.machine m) :=
  fun n i A v => v = give c m ((n:ℝ)⁻¹ • a) i A

variable {m} {f : Face}

abbrev YearPeriod (r : Run g.costumer T) (m : T.Records) (U : UFrame I) (f : Face)
    (O : Pillar.Orchard σ) := Period (m.station U f) (r.holder m) O

abbrev pricePull (q : YearPeriod r m U f O) (a : O.Fee) (i : I) (A : Tokens) :=
  ((r.locker i).gear.c.ev.map ((r.actor i).bill (m i) A)).pull (q.panel a i A)

/-- Terms of sale. -/
structure Earned (q : YearPeriod r m U f O) : Prop where
  rank (i a w) : (r.actor i).B.rank (c i a w).sp.carrier = 1
  sal (i a w) : (r.locker i).shelf.sal (c i a w).clip
  insured {x a} : f.White x → O.Live (q.annual.ink x) a →
    q.Insured x a (tickets c m a)
  coupon {x a A} : f.White x → O.Live (q.annual.ink x) a →
    PlainPage (m.station U f) A → (∀ᶠ i in U.f, x ≤ (A i).width) →
    Tendsto (fun i => dist (c i a (Addr (m i).tray (A i))).clip
      (pricePull q a i (A i)) / (q.c i).unit (A i).pay) U.f (𝓝 0)



variable {c} {q : YearPeriod r m U f O}

lemma Earned.give_rank (h : Earned c q) (a : O.Fee) (i : I) (A : Tokens) :
    (r.actor i).B.rank (give c m a i A).carrier = 1 :=
  h.rank i a _

lemma Earned.marker [PrintingKit] (h : Earned c q) (g : q.Good)
    {x a A μ} (l : O.Live (q.annual.ink x) a) (s : OrdMark (m.station U f) x A μ) :
    Tendsto (fun i => dist (c i a (Addr (m i).tray (A i))).clip
      (pricePull q a i (A i)) / (m.station U f).unit μ i) U.f (𝓝 0) :=
  (h.coupon s.white l (PrintingKit.ord s) s.width.le).congr'
    (((PrintingKit.claims g.printing).rate s).mono fun _ hr => congrArg (_ / ·) hr)
end Cabinet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

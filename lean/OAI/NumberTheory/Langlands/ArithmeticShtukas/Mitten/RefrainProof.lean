module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Encore.Reflect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Encore.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# Repeating earned plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open Filter LatticeModifications Custodian
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall Cabinet

-- composite definitional equalities of the repetition
set_option backward.isDefEq.lazyProjDelta false

namespace Encore

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I J : Type} {U : UFrame I} {V : UFrame J} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Pillar.Orchard σ} {f : Face}

abbrev Panel (r : Run g.costumer T) (m : T.Records) :=
  ∀ i A, (r.holder m i).c.Cut ((r.years.machine m).V i A)

def sign (p : Panel r m) : Plate (r.month m).lamp :=
  fun i A => (r.holder m i).showCut (p i A)

def distance (c : Cabinet r O) (p : Panel r m) (a : O.Fee) (i A) :=
  dist (c i a (Addr (m i).tray A)).clip
    (((r.locker i).gear.c.ev.map ((r.actor i).bill (m i) A)).pull (p i A))

structure Pledge (c : Cabinet r O) (U : UFrame I) (f : Face) (x : Qty)
    (a : O.Fee) (p : Panel r m) : Prop where
  sal {A u} : OrdMark (m.station U f) x A u →
    ∀ᶠ i in U.f, (r.holder m i).sal (p i (A i))
  lim {A u} : OrdMark (m.station U f) x A u →
    Tendsto (fun i => distance c p a i (A i) / (m.station U f).unit u i) U.f (𝓝 0)

variable {c : Cabinet r O} {x : Qty} {a : O.Fee}

lemma Pledge.pull [U.CI] (ρ : V.Reindex U) {p : Panel r m} (h : Pledge c U f x a p) :
    Pledge (replies c ρ) (m := copybook m ρ) V f x a (fun j => p (ρ j)) where
  sal := fun o => reflect ρ (fun i A _ => (r.holder m i).sal (p i A)) h.sal o
  lim := fun o => reflect_limit ρ
    (fun i A u => distance c p a i A / ((m.station U f).s i).unit u) h.lim o

variable {q : YearPeriod r m U f O}

lemma Pledge.ord_le {p t : Panel r m} (h : Pledge c U f x a p)
    (g : Pledge c U f x a t) (holds : Operating q) :
    OrdLE (m.station U f) x (sign p) (sign t) := by
  intro A u o
  have tst := ((h.lim o).add (g.lim o)).div_const q.W
  rw [add_zero, zero_div] at tst
  have page := holds.bank.toGood.printing.written
  rw [holds.actual.book] at page
  have pos (i) : 0 < (m.station U f).unit u i := Scale.unit_pos ..
  refine squeeze_zero'
    (.of_forall fun i => div_nonneg (Lamp.ν_nonneg ..) (pos i).le) ?_ tst
  filter_upwards [h.sal o, g.sal o, page, holds.actual.tray, holds.actual.sound,
    o.allowed.valid, o.plain] with i left right write eq sound sub plain
  rw [eq] at write
  have split := Costume.bill_auth (holds.actual.ready i) sound write sub plain
  rw [← add_div, div_right_comm (_ + _)]
  have width : q.W = (r.holder m i).width :=
    (holds.width i).trans (holds.ground.width i).symm
  rw [width]
  exact div_le_div_of_nonneg_right
    (via_bill (holds.ground.sleeve i).valid split _ left right) (pos i).le

lemma Pledge.both {p t : Panel r m} (h : Pledge c U f x a p)
    {a' : O.Fee} (j : Pledge c U f x a' t) (v : Operating q) (e : a = a') :
    OrdLE (m.station U f) x (sign p) (sign t) ∧
    OrdLE (m.station U f) x (sign t) (sign p) := by
  subst a'
  exact ⟨h.ord_le j v, j.ord_le h v⟩

variable [PrintingKit] [PeriodKit]

lemma pledge (earns : Earned c q) (holds : Operating q)
    (l : O.Live (q.annual.ink x) a) :
    Pledge c U f x a (q.panel a) where
  sal := fun o =>
    ((PeriodKit.sound holds.bank.toGood).bid (PrintingKit.ord o)).sal _ l.valid
  lim := fun o => earns.marker holds.bank.toGood l o

variable [Period.TillKit]
    {R : Roster} {H : Wall.Shape R} {Q : Counter H f}
    {p : O.Prices Q} {s : Radiation r m}

lemma fee_pledge (earns : Earned c q) (holds : Operating q)
    (ok : (cashier q p s).Opened) {b} (l : Q.ledger.live x b) (k : Bool) :
    let a : O.Fee := (cashier q p s).salary.recipe.due b k
    Pledge c U f x a (q.panel a) := by
  apply pledge earns holds
  have a : O.Live (q.annual.ink x) ((cashier q p s).fee b) :=
    (Period.TillKit.active ok).posted.live l le_rfl
  cases k
  · exact a
  · exact a.shift holds.bank.toGood.sound holds.bank.toGood.imprint.pos.le

lemma encore (ρ : V.Reindex U) {q' : YearPeriod (reprise r ρ) (copybook m ρ) V f O}
    {s' : Radiation (reprise r ρ) (copybook m ρ)}
    (e : Earned c q) (e' : Earned (replies c ρ) q')
    (h : Operating q) (h' : Operating q')
    (ok : (cashier q p s).Opened) (ok' : (cashier q' p s').Opened) :
    Deposit.Refrain ρ (cashier q p s).deposit (cashier q' p s').deposit where
  reel l :=
    let t := e.capital ok _ _ l
    ⟨_,t.1,(e'.capital ok' _ _ l).1,t.2⟩
  plate {x b} l k := by
    let := h.ci
    have left := (fee_pledge e h ok l k).pull ρ
    have right := fee_pledge e' h' ok' l k

    refine left.both right h' ?_
    cases k
    · rfl
    · have w : q.W = q'.W :=
        let j := Classical.choice V.nonempty
        (h.width (ρ j)).trans (h'.width j).symm
      exact congrArg (fun v i => (cashier q p s).fee b i + v) w

end Encore

theorem EncoreLaw.build [PrintingKit] [PeriodKit] [Period.TillKit] :
    EncoreLaw where
  encore := Encore.encore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

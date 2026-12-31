module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.PalisadeSticker
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-!
# Honest cabinet pricing in a Maze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Cabinet

open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Pillar.Orchard σ}
    {f : Face} {q : YearPeriod r m U f O}

variable [Serre.Available.{0}]
variable [PrintingKit] [Period.TillKit]
variable {R : Roster} {H : Wall.Shape R} {Q : Counter H f}
  {a : Period.Till (m.station U f) (r.month m) (r.holder m) Q}

theorem honest (op : Operating a.era) (adj : (m.station U f).Adjusted) (h : a.Opened)
    (stout : ∀ x, Valuable (m.station U f) Q.ledger.heading x →
      a.deposit.office.Stout (m.station U f) x)
    (c : Cabinet r a.O) (e : Earned c a.era) :
    a.deposit.office.Honest (m.station U f) Q.ledger.heading
      (fun d b => Sticker c m (a.salary.recipe.due d b)) := by
  apply (Office.honest_duo stout).of_adjacent adj h.lamps
  intro x d l b
  have p := (Period.TillKit.active h).posted.toValid.live l le_rfl
  have l' : a.O.Live (a.era.annual.ink x) (a.salary.recipe.due d b) := by
    cases b
    · exact p
    · have w : 0 < a.era.W := by
        obtain ⟨i⟩ := U.nonempty
        rw [op.width i]
        exact op.ground.pos _
      exact p.shift h.bank.sound w.le
  exact (adjacent op e l').symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Cabinet

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

namespace Arena

def Hardy (a : Arena x t s U f D ι) : Prop :=
  a.old.st.Adjusted ∧ ∀ p, Valuable a.old.st a.old.head p → a.office.Stout a.old.st p

end Arena

namespace Maze

open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

variable (M : Maze t w z L Q)
variable (k : Floor z U) (r : k.x.Forms t)

open Lab
def fare (d : Q.Yaw) : L.O.Fee := M.price.read (Q.costs.cost (qr d))

def remit (d : Q.Yaw) : Bool → L.O.Fee
  | false => M.fare d
  | true => Pillar.addC (M.fare d) z.W

lemma remit_eq (u) (d : Q.Yaw) (b : Bool) :
    M.remit d b = (M.till k r u).salary.recipe.due d b := by
  cases b <;> rfl

abbrev sales : Cabinet (k.run t s) L.O :=
  M.chief.cabinet s k.c k.H (width z)

def docket (C : Cabinet (k.run t s) L.O) (d : Q.Yaw) (b : Bool) :
    Plate ((k.run t s).month r).lamp :=
  Cabinet.Sticker C r (M.remit d b)

/-- Deterministic price Year plates for every floor. Does not depend on a tower,
or epochs or deck; the sheet's yaw, not the sheet width. -/
abbrev plates := M.docket k r (M.sales k)

variable [PrintingKit] [Period.TillKit] [JacketKit]

namespace Finance

variable {M k r} (pay : M.Finance v) (h : k.Tower μ f r)

lemma honest (d : (pay.paid k h).Hardy) (C)
    (e : Cabinet.Earned C (M.era k r (pay.earns h.toStatus h.high).lit)) :
    (pay.paid k h).office.Honest (pay.paid k h).old.st
      (pay.paid k h).old.head (M.docket k r C) := by
  have ok := pay.earns h.toStatus h.high
  have reg := pay.toKey.register v ok
  have eq : M.docket k r C = fun a b =>
      Cabinet.Sticker C r ((M.till k r ok.lit).salary.recipe.due a b) := by
    funext a b
    exact congrArg (Cabinet.Sticker C r) (M.remit_eq k r ok.lit a b)
  rw [eq]
  exact Cabinet.honest ok.operating d.1 reg.opened d.2 C e

lemma honest_plates (d : (pay.paid k h).Hardy) :
    (pay.paid k h).office.Honest (pay.paid k h).old.st
      (pay.paid k h).old.head (M.plates k r) :=
  pay.honest h d _ (pay.earns h.toStatus h.high).earned

end Finance
end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

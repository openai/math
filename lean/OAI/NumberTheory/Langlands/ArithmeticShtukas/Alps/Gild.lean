module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Podium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment

/-!
# Tyrol chambers: legacy yearly certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}

variable (M : Maze t w z L Q)

open Teller Cabinet

section
variable [Custodian.Period.TillKit] [Deposit.BillingLaw]

variable {T : Theme I} {a : Run g.costumer T} {r : T.Records}

theorem gild {q : YearPeriod a r U f L.O} {sun : Radiation a r}
    (ok : a.Registered (cashier q M.price sun) (dims S))
    {d : Cabinet a L.O} (paid : Earned d q) :
    let D := (cashier q M.price sun).deposit
    (M.sprite r d).Glows (D.edict (a.years.wharf r U f)) (f.light (dims S)) D.office :=
  Sparkler.glows ok.fits.window
    (fun _ i A => paid.give_rank _ i A)
    (paid.capital ok.opened) ok.dim.le

end

namespace Finance

variable [JacketKit] {μ : Mist l y t} {v : t.Valid}
variable {M} (pays : M.Finance v) {k : Floor z U} {r : k.x.Forms t}
  (h : k.Tower μ f r)

include pays h
omit [JacketKit] in
/-- Till earns here, and across any trail. -/
lemma won : M.Earns k r v := pays.earns h.toStatus h.high

variable (p : (pays.paid k h).Trail)

lemma draw : M.Visits k p.e p.n :=
  pays.visits h.toArea p.seen.toPageOK h.high

/-- D engine's deposit. -/
abbrev ticketD := (M.till k r (pays.won h).lit).deposit

/-- EP engine's deposit. -/
abbrev ticketEP := (M.epTill k p.e p.n (pays.draw h p).lit).deposit

variable [Custodian.Period.TillKit]

omit [JacketKit] in
lemma ticketWindow :
    (pays.ticketD h).Window (k.x.dYears t s |>.wharf r U f) :=
  (pays.toKey.register _ (pays.won h)).fits.window

variable [Deposit.BillingLaw]

theorem gildD {d : Cabinet (k.run t s) L.O}
    (earn : Earned d (M.era k r (pays.won h).lit)) :
    (M.sprite r d).Glows (pays.paid k h).old (f.light (dims S)) (pays.paid k h).office := by
  have a := M.gild (pays.toKey.register _ (pays.won h)) earn
  exact {
    rank := a.rank
    guard := a.guard
    bright h g := ⟨(a.bright h g).axis,(a.bright h g).license⟩
    washes := a.washes
  }

theorem gildEP {d : Cabinet (k.epRun w) L.O}
    (earn : Earned d (M.epEra k p.e p.n (pays.draw h p).lit)) :
    (M.sprite p.n d).Glows p.edict (f.light (dims S)) p.office :=
  M.gild (pays.toKey.epRegister (pays.draw h p)) earn

omit [Custodian.Period.TillKit] [Deposit.BillingLaw] in
lemma welcomes : ∀ᶠ ij in k.burst.f,
    z.v.Guest (p.turns ij.1 ij.2).val Z (z.venue p.e) := by
  have slot := pays.slots; subst Z
  exact (pays.islet k.burst).turn p.e (fun ij => p.spin ij.1 ij.2)

theorem twinkles :
    (M.twinkle k p.n p.turns).Glows p.edict (f.light (dims S)) p.office :=
  pays.gildEP h p ((pays.draw h p).earns p.turns (pays.welcomes h p))

end Finance
end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Legacy sun emits here and across every trail
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Teller Wall
section

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {w : Wharf M} {v : Viewer M} {Q : Counter S w.st.F}
    {D : Deposit w.st v Q} {b : Q.Yaw} {c : Sun M} {k : Bool}

lemma emits_old (ray : D.teller.emits b c k) :
    c.Emits w.st.U (D.edict w).toOrders b k := by
  -- As in Shell.Honest.radiant
  constructor
  · intro q h
    apply (motion_iff ..).mpr
    exact .inr (.inr (.ray c b q k ray h))
  · rintro rfl
    apply (shot_iff ..).mpr
    exact .inr (.block c b ray)

end

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}

variable (M : Maze t w z L Q)

namespace Finance

variable [JacketKit] {μ : Mist l y t} {v : t.Valid}
variable {M} (pays : M.Finance v) {k : Floor z U} {r : k.x.Forms t}
  (h : k.Tower μ f r)

lemma emits_both {b c kill} (ray : (pays.ticketD h).teller.emits b c kill) :
    c.Emits U (pays.paid k h).old.toOrders b kill ∧
    ∃ t₀ : ℝ,
      c = k.x.solar s r k.H t₀ ∧
      ∀ p : (pays.paid k h).Trail,
        (k.epSolar w p.n t₀).Emits k.burst p.edict.toOrders b kill := by
  have rayD := emits_old (w := (k.x.dYears t s).wharf r U f) (D := pays.ticketD h) ray
  refine ⟨⟨rayD.pulse,fun kill => .inl (rayD.kill kill)⟩,?_⟩
  obtain ⟨r,p,l,bEq,cEq,kill⟩ := ray
  refine ⟨_,cEq,fun p' => emits_old
    (w := (k.x.epYears s w.polished).wharf p'.n k.burst f) (D := pays.ticketEP h p') ?_⟩
  exact ⟨r,p,l,bEq,rfl,kill⟩

/-- Every old ray passes. -/
def Rays (β : (pays.paid k h).Ballot) : Prop :=
  ∀ ⦃b c kill⦄, (pays.ticketD h).teller.emits b c kill →
    let e := (pays.paid k h).edict β
    e.guard.OK U c.shot ∧ c.Emits U e.toOrders b kill

variable {pays h} {β : (pays.paid k h).Ballot}
variable [Custodian.Period.TillKit] [Deposit.BillingLaw]

lemma legacy_basic :
    (pays.paid k h).old.Basic := by
  have a := (pays.ticketWindow h).honest.basic
  exact ⟨a.toBasic,a.heading⟩

lemma Rays.bond (b : pays.Rays h β) :
    Q.Bond ((pays.paid k h).edict β) Q.bill where
  healthy := pays.healthy
  basic := (pays.paid k h).vase.basic _ _ _ _ legacy_basic
  accord := Q.accord
  scalar _ p := by
    obtain ⟨c,r⟩ := (pays.ticketWindow h).toPosted.emits _ p
    exact ⟨c,b r⟩
  kill := by
    obtain ⟨_,p,c,r⟩ := (pays.ticketWindow h).honest.kill 1 one_pos
    rw [one_smul] at r
    exact ⟨_,p,c,b r⟩

end Finance
end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

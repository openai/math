module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Flare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flint

/-!
# Paid rights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}
variable {x : Rise l y I}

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

open Cabinet Teller

variable {d : Cabinet (k.run t s) L.O}

omit [JacketKit] in
lemma secured
    (u : M.chief.Qualified k.c k.H k.deck v d) :
    Earned d (M.era k r (pays.won h).lit) ∧
      ∀ i, Chief.Fenced v k.cabin (k.H i) (d i) := by
  cases u with
  | here =>
    exact ⟨(pays.won h).earned, fun i => pays.agrees.guarded _ _⟩
  | reduce _ hi le =>
    exact ⟨(pays.won h).narrow hi le, fun i => pays.agrees.guard_reduced _ _ _ (le i)⟩
  | haul _ _ =>
    exact ⟨(pays.won h).recore .., fun i => pays.agrees.guard_hauled _ _ _ _⟩

variable [Dust.ChartKit]

lemma award_mate (p : (pays.paid k h).Trail)
    {E : Cabinet (k.epRun w) L.O}
    (guard : ∀ i, Chief.Fenced v k.cabin (k.H i) (d i))
    (catchEP : Chief.Catches v p.turns d E)
    (b : Q.Yaw) (i) (A : Tokens)
    (pl : A.Plain) (inK : A ⊆ ((pays.paid k h).old.st.K i).tokens) :
    ((p.twins i).fleet.enamel ((pays.paid k h).j.level i)).MoverMate
      ((M.sprite r d).spark b i A) (fun j => (M.sprite p.n E).spark b ⟨i, j⟩ A) := by
  have ok := pays.paid_ground k h
  have epi := ok.ok p.seen
  have ex : (p.twins i).Exact :=
    { charter := w.charter
      soundD := ok.status.sound _
      soundA _ := epi.sound _
      trayD := rfl
      trayA j := ok.status.tray_ep epi ⟨i, j⟩ }
  let c := M.yawCost b
  exact (p.twins i).echo_award ((pays.paid k h).j.level i) ex inK pl
    (fun addr => (d i c addr).sp)
    (fun j addr => (E ⟨i,j⟩ c addr).sp)
    (guard i c _) (catchEP i c _)

variable [Custodian.Period.TillKit] [Deposit.BillingLaw]

theorem brilliant
    (u : M.chief.Qualified k.c k.H k.deck v d) :
    (pays.paid k h).Brilliant (M.sprite r d) (f.light (dims S)) where
  level _ := rfl
  head := rfl
  here := pays.gildD h (pays.secured h u).1
  away p := by
    obtain ⟨_, c, e⟩ := (pays.draw h p).more v p.turns (pays.welcomes h p) u
    exact ⟨_, pays.gildEP h p e, pays.award_mate h p (pays.secured h u).2 c⟩

open Forge
variable [BurstLaw] [WheelLaw] [DialLaw]

theorem gold (sp : (pays.paid k h).Sponsor) :
    pays.Powered k h (pays.paid k h).beta := by
  have bond := (pays.rays h sp).bond
  have ok := pays.paid_ground k h
  have here := pays.brilliant h .here
  have d := here.empowers ok sp
  have ledger := (pays.ticketWindow h).toPosted.ledger
  have : ((pays.paid k h).edict (pays.paid k h).beta).st.U.CI := (pays.ticketWindow h).ci
  exact {
    prize := Prize.paid bond.basic rfl pays.healthy ledger d
    bond := bond
    sparkle := d
    glint H le hi := (pays.brilliant h (.reduce H hi le)).empowers ok sp
    ferry c j := (pays.brilliant h (.haul c j)).empowers ok sp
    twinkle p := (pays.twinkles h p).toEmpowers
    cure := Sparkler.cure bond.basic rfl ledger d (here.warms ok sp)
  }

end Finance
end Maze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

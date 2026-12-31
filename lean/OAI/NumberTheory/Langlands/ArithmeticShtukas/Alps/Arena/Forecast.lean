module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastTender
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Filing

/-!
# Clearance kernel criterion interfaces

* `Alerts`: sleeves (kiosk at sleeve width L); continuation.
* `Sprinkles`: pulse-to-source solution of a clearing challenge
  from one trial. Plates literal (up to a power leak).

P5 wedge specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

/-- Pulse certificate at positive width. -/
abbrev Blossom := ∀ (_ : I → Marker) (Y : I → Tokens), PIT.Pulse a.engine Y → Prop

/-- Credential of one packet visiting the case. -/
structure Star (b : TestCase a.engine D) (z : Sheet a.engine.N D) : Prop where
  lit : Lit a.old.st a.old.head (b.ctx.sheet * z)
  marked : MarkedFee a.old.st a.old.head (b.caster.sheet a.engine * z)
  badge : Badge a.old.st (b.caster.sheet a.engine * z).box b.stamp.mark

/-- Credential of one arm. -/
def Stars (b : TestCase a.engine D) (z z' : Sheet a.engine.N D)
    (f : MX a.engine z.box z'.box) :=
  a.kiosk.License (b.ctx.sheet * z) (b.ctx.sheet * z') (f.wl b.ctx.sheet.box)

variable {d : Term I D}

/-- Year goals. Alerts need not know guard width(s). -/
structure Alerts (b : TestCase a.engine D) (r : Region a.engine)
    (c : Challenge a.engine d) : Prop where
  bank : BankZone U r
  stamp : b.stamp.Normal a.old.st
  fresh : ∀ᶠ i in U.f, b.Fresh i
  apart : apartFrom a.old.st b.caster.text d.text
  start : a.Star b (d.sheet a.engine)
  port (j) : a.Star b (c.port j)
  dest (k) : a.Star b (c.dest k)
  tall : OrdLE a.old.st (b.caster.tag + d.tag).width ⊤
    (a.office.duo.hi (b.caster.tag + d.tag).yaw)
  dyed : Dyed a.old.st (b.caster.tag + d.tag).width (together b.caster.text d.text) b.stamp.mark
  aim (k) : a.Stars b (d.sheet a.engine) (c.dest k) (c.aim k) ∧ (c.aim k).Uses U r
  via (j k) : a.Stars b (c.port j) (c.dest k) (c.via j k) ∧ (c.via j k).Uses U r
  solved (p : _) : a.crew p → c.Solved p b.ctx
  continuation : ∃ h : c.Next, (∀ k j, a.Stars b (c.dest k) (h.dest j) (h.map k j)) ∧
    (∀ p, a.crew p → h.Exact p b.ctx)

/-- Issued to a literal row at a receipt with leak of the given depth. -/
def LitRow (r : Region a.engine) (d : I → ℕ) (k : Bool) (z : Sheet a.engine.N D)
    (u : Shot a.engine z.box) :=
  ∀ᶠ i in U.f, (a.office.map u i).range ≤
    a.office.slice z k (padlock r z.box) i ⊔ (a.office.ink i).foot _ (d i)

/-- Licensed and supported. -/
def Screened (r : Region a.engine) (G : I → ℝ) {x y} (f : MX a.engine x y) :=
  f.Uses U r ∧ (a.rd.guard a.v G).OK U f

/-- Issue criterion, specifying guard at G (e.g. G = a.H). -/
def Sprinkles (G : I → ℝ) (P : a.Blossom) :=
  ∀ (b : TestCase a.engine D) r (d : Term I D) (c : Challenge a.engine d), a.Alerts b r c →
    ∀ n : ℕ,
      let x := b.caster.sheet a.engine
      let Y := together b.caster.text d.text
      ∃ v : PIT.Pulse a.engine Y, a.Screened r G (PIT.Pulse.shot v) ∧ P b.stamp.mark Y v ∧
      ∃ y : ∀ j, Shot a.engine (x * c.port j).box,
        (∀ j, a.Screened r G (y j) ∧ a.LitRow r (fun _ => n) false (x * c.port j) (y j)) ∧
        ∀ k, a.LitRow r (fun _ => n) true (x * c.dest k) (c.residual b.caster v y k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

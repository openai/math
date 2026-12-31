module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Role
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chit
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator

/-!
# Timbral stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

variable [VelocityKit.{0}]

abbrev bullet (x : Host l y) := (t.issuer x).bullet

/-- Timbral bid. -/
abbrev bid (x : Host l y) : Tender.Quote S (t.sys x) :=
  (t.bullet x).ticket (t.shed x)

def ask (x : Host l y) : (t.script x).Request where
  agenda := Tender.agenda (t.bid x)
  scale := (B.fuel S).regulator (t.shed x).t.sched

variable {I : Type} (x : I → Host l y)

/-- Family of bids. -/
abbrev purse : Tender.Purse S (t.reelSys x) := fun i => t.bid (x i)

abbrev patch : (t.theme x).Patch := fun i => t.ask (x i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

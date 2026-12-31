module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear

/-!
# Gloss for Era venues

Given the ballot and reads of the era arena, their property
for any playbill they generate, subject to production and exterior.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}

variable [AddCommGroup D]

def Arena.Gloss (a : Arena x t s U f D ι) (β : a.Ballot) : Prop :=
  ∀ (p : x.Reads) (b : Playbill a.engine D ι),
    b.edict = a.edict β →
    b.reader = a.watch p →
    b.Exterior →
    ∀ {L n}, b.Production L n → b.Polished L n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

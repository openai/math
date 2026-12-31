module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GreenThumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
# Radish: horizontal solver charter in D bare arenas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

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
variable {f : Face} {D ι : Type}
variable (a : Arena x t s U f D ι)

variable [AddCommGroup D]

def Radish (β : a.Ballot) (G : I → ℝ) :=
  ∃ T : Turnip a.engine,
    (∀ peel, T.Strong a.hedge (a.rd.guard a.v G) peel) ∧
    ∀ r, a.crew r → (a.rawBill β r).Setup → (a.rawBill β r).GreenThumb T

/-- Bare arena properties (definitional for the bare mug). -/
structure Pale : Prop where
  season : a.j = .bare
  hi : a.office.duo.hi 0 = ⊤
  lo : a.office.duo.lo 0 = Plate.push ⊤ a.office.lamp.τ
  live (z) : f.White z → a.vase.head.live z 0

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

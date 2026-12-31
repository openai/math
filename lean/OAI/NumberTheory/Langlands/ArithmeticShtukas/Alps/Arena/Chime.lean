module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-! Bare-axis activation in either a bare or a paid season. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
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

namespace Arena

variable (a : Arena x t s U f D ι)

/-- The whole bare forge. -/
abbrev harp (w : Qty) : Forge a.engine :=
  (x.dYears t s).axis (x.dButtons t s) (dims S) a.r w

/-- Bare axes in an arena are active. -/
structure Nickel [AddCommGroup D] (β : a.Ballot) : Prop where
  /-- Bare issues pass the guard, even at any height. -/
  accepts H i {A : Tokens} {v : (a.engine.R i).Mover A} :
    A ⊆ (a.old.st.K i).tokens →
    x.dButtons t s i (a.r i) A v →
    (a.rd.guard a.v H).accepts i (Forge.toCar i v)
  /-- Bare axes are fully stocked at the guard. -/
  stock w E k : (a.harp w).Stock (a.edict β).st (a.edict β).guard E k
  /-- They are bright (with renewed approval). -/
  bright {w} : f.Sunray w → (a.harp w).Bright w.path (a.edict β)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

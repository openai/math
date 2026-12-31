module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Model

/-! # Literal pigment criterion -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

def Pastel (M : Model t hp s l y) (v : t.Valid) : Prop :=
  ∀ z {k c : Cabin} (ρ : k.Reindex c) r,
    M.pigment z ρ r = t.recore v (z.v,c) ρ r

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage

/-! # Clearance on every arc -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open Alps ArcRY LatticeModifications Place Cyc

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {p : Nat.Primes} {l : g.setup.Scope p}
variable {B : Backdrop} [QLinear B.N] {G : Foundry B g.setup}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : G.Shop}

set_option backward.isDefEq.lazyProjDelta false

def Gateway (g : Config F)
    {l : g.setup.Scope p} {G : Foundry B g.setup} {s : G.Shop}
    (M : Model t hp s l (fun _ => g.slot l))
    (a : Tariff hp s l) : Prop :=
  ∀ (X : Spark g), X.Short →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
      {k : Stage g.d.N} {y : k.Packet} {r : Passage p y U V},
      r.Valid → Winter M X.face (r.channel g l X.colors) a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

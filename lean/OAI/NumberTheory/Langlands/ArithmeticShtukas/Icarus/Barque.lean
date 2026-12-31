module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Elbow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Inlay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-!
# Lifting the Elbow to raw stations

Interface (`Barque`). We use the untrimmed pod and two legs, packaged as a
`Tyrol.Inlay`. A lift gives compatible arrows from the home scene, commuting
with the EP and recore operations on raw stations.

The `Model` is only mentioned so `Elbow.Loaded` can be used verbatim; the
separate paint equality calls for the concrete raw repaint to agree with the
fleet at both ends. For the intended model, it follows from
`Elbow.Loaded.pairs`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply Place Rush Lander Alps Coat Tyrol

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable [JacketKit] [Dust.ChartKit] {Fl : Fleet B.rates p}
variable (day : t.DayRights s l y Fl)

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Channel l y U V} {f : Face}

abbrev Elbow.inlay (b : Elbow t hp s x f) (n : b.atlas.Fleet)
    (raw : ∀ c, (x.hall c).RawD s (n c)) : Inlay hp s x f where
  pod c := (raw c).pod day.amber.valid (stage V) f
  epic c := (raw c).ferry day (stage V) f
  recore c k ρ := (raw c).swirl ρ (raw k) day.amber.valid (stage V) f (x.hall c).W₀

/-- Raw-station lifting principle. -/
def Barque : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {x : Channel l y U V} {f : Face} {b : Elbow t day.mood.polished s x f}
    {M : Model t day.mood.polished s l y} {k : b.atlas.Voyages} {n : b.atlas.Fleet},
    b.Equipped (dims S) → b.Loaded M k n →
    (∀ (c d : Cabin) (ρ : d.Reindex c), (x.hall c).paint day.amber.valid ρ (n c) = n d) →
    ∀ (raw : ∀ c, (x.hall c).RawD s (n c)), (Elbow.inlay day b n raw).Lift b.wing

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

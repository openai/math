module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Lace

/-!
# Dine: a literal Patchwork station by Menu at G

Exact-word guarantees, and exact rate table at full tray,
including marker boosters on literal tags. For annual credentials at full
tray (`Receipt`) see also `../../LatticeModifications/CloudKitchen/Burst`.

This is used on the d+1 bridge to a distinguished singleton station, not
demanding every charge on a travel itinerary use a literal prescription.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply
open Costume Patchwork LatticeModifications.CloudKitchen Vitrine

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}

variable (W : Hanger g)

section

variable (S : Finset Nat.Primes) (s : Stage g.d.N)

abbrev chefs (I : Type) : Yearly W.foundry.costumer ((W.G S s).script.theme I) :=
  fun _ => W.hall.actor (W.glook S s)

abbrev tickets (I : Type) : ∀ i, (chefs W S s I i).View :=
  fun _ => (W.glook S s).v

variable {I : Type} {U : UFrame I}

abbrev tips (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (p : Mount U) :=
  fun i => (W.bg.fuel g.setup).rates (settlementSchedule 0 x i) (p.all.tray i)

abbrev Supper (L : CloudKitchen.Ribbon W.bg.N.op)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) {p : Mount U} {m}
    (z : p.Route ((W.G S s).years I) m) : Prop :=
  Banquet (chefs W S s I) (tickets W S s I) ((W.G S s).gPatch x) L (tips W x p) z

end

def Plans (L : CloudKitchen.Ribbon W.bg.N.op) : Prop :=
  ∀ (S : Finset Nat.Primes) (s : Stage g.d.N)
    {I : Type} {U : UFrame I} (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (p : Mount U) {m},
    g.S₀ ⊆ S → g.Variegated s U x →
    p.Valid → p.F ⊆ x.shape → (p.d : ℕ) = g.clock.totalDim →
    ((W.G S s).gPatch x).OK {p.a} m →
    ∃ z : p.Route ((W.G S s).years I) m, Supper W S s L x z

def Dine : Prop :=
  ∀ L, Correct W.foundry.costumer L → Plans W L

def Dining : Prop :=
  ∃ b : Bias W.B.R, Plans W (lace W.toWarehouse b)

theorem invite [W.toWarehouse.Equipped] (hb : Nonempty (Bias W.B.R))
    (h : Dine W) : Dining W := by
  obtain ⟨b⟩ := hb
  exact ⟨b,h _ (lace_correct W.toWarehouse b)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen

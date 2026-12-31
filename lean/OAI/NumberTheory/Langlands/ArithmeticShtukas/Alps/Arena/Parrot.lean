module

public import OAI.NumberTheory.Langlands.LatticeModifications.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Bundle

/-!
# Flights

In an arena that flies, one has the following improved sepia
for each ballot. After whiskering by compatible freight, the
kite legs have literal echoes in every trail, invertible there
on air.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Hangar
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable [AddCommGroup D] {a : Arena x t s U f D ι}

namespace Trail

variable (c : a.Trail)

abbrev fledgling (b : Batch a.engine.N) : Batch c.engine.N :=
  fun j => (c.twins j.1).fleet.pA (b j.1) j.2

structure Wingbeat {b d} (f : MX a.engine b d)
    (g : MX c.engine (c.fledgling b) (c.fledgling d)) : Prop where
  echo : ∀ᶠ i in U.f, ∀ w mask (mask' : ∀ j, c.engine.Mask ⟨i,j⟩),
    (c.twins i).fleet.EchoM w (f.val i mask)
      (fun j => g.val ⟨i,j⟩ (mask' j))
  iso : (c.office.airMap c.edict.st g).IsIso

end Trail

variable (a)

structure Beacon (β : a.Ballot) (r : Region a.engine)
    {b d : Stamp a.engine} (w : Kite a.engine b d) : Prop
    extends w.Sepia a.office (a.edict β) r where
  clear : w.Rig (fun f => Hangar.Clear (a.edict β) (Hangar.steady f))
  watch (z : Entry I D) (p : Batch a.engine.N) :
    Draftable a.old.st z.width p → b.Fits a.old.st p → d.Fits a.old.st p →
    w.Rig fun f => ∀ c : a.Trail, ∃ g, c.Wingbeat (wing f p) g

def Flies :=
  ∀ (β : a.Ballot) (r : Region a.engine), BankZone U r →
    ∀ {b d}, Stamp.Balanced a.old.st b d →
      ∃ w : Kite a.engine b d, a.Beacon β r w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Notes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounty

/-!
# Denominations for a shipment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
open scoped WindowOp
variable (v : t.Valid)
variable {I : Type} (U : UFrame I) (x : I → Host l y) (a : Host.Posts x)
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
open Supply
variable [VelocityKit.{0}]
variable (z : I → Badge → ℕ) (A : Badges)

abbrev dues (B : Backdrop) (i : I) := (x i).1.base.bounty (B.fuel S) (z i) A

abbrev basis (g : Foundry B S) (i : I) := g.lib.v (A.withZoom (z i))

abbrev ActualCut (m : Actual B p) :=
  ∀ j : Host.Ix x, FCut m (loc B S z A j.1)

variable (d : I → ℝ) (pos : ∀ i, 0 < d i)

abbrev ActualPass (m : Actual B p) :=
  ∀ j : Host.Ix x, Plate m (loc B S z A j.1) (d j.1)

variable (g)

abbrev coins (s : t.bids x z A) : t.Source x d (basis z A g) :=
  fun i => (t.here (x i)).coin (pos i) g (A.withZoom (z i)) (genRed (d i) (s i))

abbrev tokens (q : ActualPass x z A d m) : Target x d m (basis z A g) :=
  fun j => m.coin (pos j.1) g (A.withZoom (z j.1)) (q j)

abbrev wages (q : ActualCut x z A m) : Target x d m (basis z A g) :=
  tokens x g z A d pos (fun j => genRed (d j.1) (q j))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

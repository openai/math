module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Root

/-!
# Timbral costumes and windows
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

variable [QLinear B.N] {g : Foundry B S} (s : g.Shop)

abbrev costume (x : Host l y) : Costume g.costumer (t.script x) :=
  (t.issuer x).costume s

abbrev window (x : Host l y) := (t.here x).window (t.hereBack x)

variable {I : Type} (x : I → Host l y)

abbrev reelSys := t.sys ∘ x

abbrev theme := B.theme S (t.reelSys x)

abbrev castYear : Costume.Yearly g.costumer (t.theme x) := fun i => t.costume s (x i)

abbrev winViews (w : I → ℝ) : ∀ i, (t.castYear s x i).View :=
  fun i => (t.window (x i)).view (w i)

abbrev years (w : I → ℝ) := (t.castYear s x).years (t.winViews s x w)

abbrev buttons (w : I → ℝ) := (t.castYear s x).buttons (t.winViews s x w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

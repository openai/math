module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling

/-! Spark lifting criterion for single-mode axes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac

namespace Nickel

variable {I : Type} {M : Machine I}

abbrev Input (M : Machine I) :=
  ∀ i (_ : ℕ), ButtonPass (M.R i)

abbrev forge (n : ℕ) (w : Qty) (p : Input M) : Forge M where
  n := n
  x := w
  allow i h _ := p i h

end Nickel

open Nickel

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}

namespace Arena.Trail

variable {a : Arena x t s U f D ι} (k : a.Trail)

/-- Bare or paid inputs matching at all possibly usable spark steps
(rank one, plain, in the tray). -/
def Strikes (p : Input a.engine) (q : Input k.engine) : Prop :=
  ∀ i n (A : Tokens), A.Plain → A ⊆ (a.old.st.K i).tokens →
    ∀ v : (a.engine.R i).Mover A, (a.engine.bench i).rank v.carrier = 1 →
    p i n A v →
      ∃ v' : ∀ j, (k.engine.R ⟨i,j⟩).Mover A,
        (∀ j, (k.engine.bench ⟨i,j⟩).rank (v' j).carrier = 1 ∧ q ⟨i,j⟩ n A (v' j)) ∧
        ((k.twins i).fleet.enamel (a.j.level i)).MoverMate v v'

end Arena.Trail

/-- Repeating entry years over the cabin index. -/
abbrev Rise.repeatRate (x : Rise l y I) [AddCommGroup D]
    (θ : ℚ →+ Entry I D) : ℚ →+ Entry x.Rows D where
  toFun r := ⟨(θ r).width, fun i => (θ r).year i.1, (θ r).yaw⟩
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

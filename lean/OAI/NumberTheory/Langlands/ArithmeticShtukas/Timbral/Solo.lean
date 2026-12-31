module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Hailer

/-!
# Solo: Hailer to BP Reply
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications Display Gauss _root_.Filter

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p))

variable [VelocityKit.{0}]

abbrev bits (n : ℕ) (z : a.End) :=
  Cyc.E (Cyc.step (-n) z.1.val)

def Solo : Prop :=
  ∀ (a : Band (chart p)) (m : Cabin) {δ k : ℝ}, 0 < δ → 6*δ < 1 → 1 ≤ k →
  ∀ {A} {Y : Flow d a m A},
    (∀ᶠ j in m.V.f, Hailer d.vocal d.choir.model (bits a) δ k A (Y j)) →
    ∃ X, t.Reply a m Y (toll δ k * chance k) X ∧ rk X = chance k

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas

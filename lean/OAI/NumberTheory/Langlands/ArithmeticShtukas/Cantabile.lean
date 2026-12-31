module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bright
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel

/-!
# Transmission statement for cyclotomic columns

Axes:separator (second part), for use together with Disk specialization.
We intend `F` the FB representation of the neutral wires; `draw` the
printing of physical states (e.g. Vocal.draw). `ω` nonnegative lower bound
on v, strictly positive here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open EN ArithmeticIntersections.Meters Digit Gauss

open scoped Ac

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {X : N}

variable {p : Nat.Primes} {G : Geo finiteKit}

namespace Cantabile

abbrev pair (p : Nat.Primes) (m : ℕ) : ALab finiteKit :=
  .ofFinite (Cable.Cell p m × Cable.Cell p m)

abbrev bit : Lab finiteKit := .ofFinite Bool

abbrev leaf (p : Nat.Primes) (m : ℕ) : Lab finiteKit :=
  (pair p m).lab.prod bit

def song (M : PhysicalModel p G) (n m : ℕ) (a b T : ℝ)
    (z : Cyc.K p) : State G (leaf p m) :=
  let x := Cyc.E (Cyc.step (-n) z)
  M.read (pair p m)
    (Cable.band T (fun _ _ => Cable.scale p (Cable.Cell p m) x) a b ()) ⊗ₑ
      (0 : State G bit)

end Cantabile

open Cantabile

def Cantabile (f : Film p S F) (M : PhysicalModel p G)
    (wire : Lab finiteKit → N)
    (draw : ∀ {A}, State G A → (LForm.base (F (wire A))).Cell) : Prop :=
  ∀ (n : ℕ) {m : ℕ}, 0 < m → ∀ {a b T ω : ℝ},
    -logP p ≤ a → a < b → b ≤ 0 → b - a ≤ Real.log 2 → 0 < T → 0 < ω →
    ∀ {Z : Type} (j : Z → Cyc.K p), (∀ z, Cyc.Good (j z)) → (∀ z, ω ≤ Cyc.v (j z)) →
      f.Bright j (fun z => draw (song M n m a b T (j z)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas

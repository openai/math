module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Plant

/-!
# Planting the generic bureau tree

Pure syntax: annual horizontal mission templates with frozen colors
form the tree. Its bureau can be read against arbitrary ramps in the era.
Admissibility and validity are separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Hall

variable {F : Type} [Field F] [NumberField F] [HaveSun] {g : Config F}
  [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

/-- Horizontal generic tree, via the fixed escaping packet lag mission family. -/
def Pallas.grove (W : Pallas g) (S : Finset Nat.Primes) (s : Stage g.d.N)
    (τ : Hall.Fold W.T s.Axis) : Grove.Tree g W.bg (W.gsys S s) :=
  Grove.plant g W.T.K W.bg (W.gsys S s) s S
    (fun d hd pre X => (spin W S s τ d hd pre X).tender)

end OAI.NumberTheory.Langlands.ArithmeticShtukas

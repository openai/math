module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Return interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

class API : Prop where
  loop {R : Arith} {Λ} : EC R Λ → Nonempty (Loop R Λ.ord.cof)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

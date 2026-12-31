module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.PhysProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.StrongStencil

/-! # Payload before selection or exhaustion

Also used as the codomain in a germ of the BX assertion on a
finite set `E`, with *wide* shots. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection

abbrev Scope := ∀ o : OrdFrame, First.Case o → Prop

def Scope.wide (E : Set Nat.Primes) : Scope := fun _ i => i.Wide E

def Scope.narrow : Scope := fun _ i => i.Narrow

structure Roll (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (u : Basis) (s : Scope) where
  ordinary (o : Frame u) : Swatch B o.val.loom (First.script T C (s o.val))
  proto : PhysProto B T u

namespace Roll

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {u : Basis} {s : Scope}

def ordMarking [HaveSys] [LengthComplete B.R.G] (P : Roll B T C u s) : Marking B :=
  ⨆ o : Frame u, (P.ordinary o).mark (Meters.Ordinary.strong o.val)

variable [HaveSun] [Full B.R]

structure Valid (P : Roll B T C u s) (a : Marking B) (E : Set Nat.Primes) : Prop where
  ordinary (o) : (P.ordinary o).Valid E
  proto : P.proto.Ready E
  joint (p) : p ∈ E → Marking.JointAt (a ⊔ P.proto.marking ⊔ P.ordMarking) p

end Roll

/-- Seeds on a finite-prime set must include the places over
2 and an auxiliary prime (using 3). -/
structure Initial (E : Set Nat.Primes) : Prop where
  fin : E.Finite
  two : ⟨2, Nat.prime_two⟩ ∈ E
  three : ⟨3, Nat.prime_three⟩ ∈ E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

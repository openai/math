module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Divisibility in the degree-zero Picard
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

class DegreeDivisible : Prop where
  divisible {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} (f : X ⟶ Sp k)
    [IsProjective f] [Smooth f] [ConnectedSpace X]
    (hd : Order.krullDim X = 1) (L : X.Pic) (hL : L.degree f = 0)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    ∃ M : X.Pic, n • M = L

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

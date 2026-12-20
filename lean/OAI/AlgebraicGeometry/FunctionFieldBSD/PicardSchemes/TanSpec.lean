module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-!
# Dimension of the tangent space to Pic⁰
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

class Tangent : Prop where
  h {k : Type} [Field k] {X : SchFT k} {x : star k ⟶ X}
    {D : AGp (Sp k)} {P : Lines X (over D.alg)}
    (rep : RepresentsZero X x D P) :
    Module.finrank k D.ratLie = X.X.𝒪.self.h X.π 1

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-! # Predicate that multiplication extends addition. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {S T : Scheme.{0}} {u : S ⟶ T}

abbrev IsPlus (A : AGp S) {X : SFT T} (a : SFT.Cart u A.alg X)
    (m : X.prod X ⟶ X) : Prop :=
  (a.prod a).Comm a A.addHom m

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

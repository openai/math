module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.OC.BaseAPI

/-!
# Front-door adapter: regularity and neutral length completeness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith

lemma doors [OC.BaseAPI] (B : Base) [Full B.R] (ordinary : B.Ordinary)
    (sep : Separating B.R.N) :
    B.Regular ∧ Staff B :=
  ⟨OC.BaseAPI.regular ordinary, ordinary, inferInstance, sep⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

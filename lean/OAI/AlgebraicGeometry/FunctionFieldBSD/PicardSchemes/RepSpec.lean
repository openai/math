module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Existence of Pic⁰
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

class Picard : Prop where
  exists_rep {k : Type} [Field k] (X : SchFT k)
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π] (x : star k ⟶ X) :
    ∃ (D : AGp (Sp k)) (P : Lines X (over D.alg)),
      IsProjective D.alg.π ∧ GeometricallyConnected D.alg.π ∧
      RepresentsZero X x D P

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

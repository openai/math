module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Model
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.FibTop

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT

variable {B : Base} {A : AGp (Sp B.K)} {X : SFT B.X}

/-- Generic vertical point witnessing fiberwise regularity of
every family of translations. -/
structure TestPoint (m : Model A X) (v : B.V) (z : X.X) : Prop where
  base : X.π z = v.x
  top : FibTop X.π z
  reg : ∀ {S : SFT B.X} [Smooth S.π] (f : AH S A)
    (w : (S.prod X).X), FibTop (fst S X).hom w →
      (snd S X).hom w = z → (m.translate f).Reg w

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

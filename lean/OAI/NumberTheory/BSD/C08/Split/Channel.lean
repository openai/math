module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C08.Split

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] {A S B V U : C.Obj}

/-- Apply a row-operator with a tail factor present. -/
def withTail (q : A ⊗ₒ S ⟶ₒ B) (V : C.Obj) : A ⊗ₒ S ⊗ₒ V ⟶ₒ B ⊗ₒ V :=
  q ⊗ₕ V.id ∘ₒ (A.assoc S V).symm.hom

/-- Feed the encoded input through `q`. -/
def feed (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V) : A ⊗ₒ U ⟶ₒ B ⊗ₒ V :=
  withTail q V ∘ₒ A.id ⊗ₕ w

def Channel (q : A ⊗ₒ S ⟶ₒ B) (θ ζ : ℝ) : Prop :=
  ∀ (D X : C.Obj) (f : X ⟶ₒ A ⊗ₒ D),
    θ * f.rk - ζ * D.vol ≤
    (feed q (D.braid S).hom ∘ₒ (A.assoc D S).hom ∘ₒ f ⊗ₕ S.id).rk

end OAI.NumberTheory.BSD.C08.Split

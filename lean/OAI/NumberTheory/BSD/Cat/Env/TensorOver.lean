module

public import OAI.NumberTheory.BSD.Cat.Env.Over
public import OAI.NumberTheory.BSD.C03.Tensor

/-!
# Tensor data over a fixed generic tensor category
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC

/-- As `AC.Tensor`, with the generic tensor as a parameter. -/
structure TensorOver (A : AC) [A.G.Tensor] where
  [tensorC : A.C.Tensor]
  [volG : A.G.TensorVol]
  [flatG : A.G.TensorFlat]
  [monoidal : A.η.Monoidal]
  tf_unit : TF A.C.unit
  tf_tens {X Y : A.C.Obj} : TF X → TF Y → TF (X ⊗ₒ Y)
  flat {X : A.C.Obj} : TF X → X.Flat
  degree_tens {X : A.C.Obj} (hx : TF X) (Y : A.C.Obj) :
    A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y
  unit_injective (n : ℕ) : Injective ((n+1) • A.G.unit.id)

@[implicit_reducible] def TensorOver.toTensor {A : AC} [t : A.G.Tensor]
    (T : TensorOver A) : A.Tensor :=
  { T with tensorG := t }

@[implicit_reducible] def tensorOver (A : AC) [t : A.Tensor] : TensorOver A :=
  { t with }

/-- Version over a fixed generic tensor category. Sometimes useful to
pin down typeclass inference: the `Tensor` parameter written literally
over `G`. -/
abbrev Over.Tensor {G : Stage} (B : Over G) [t : G.Tensor] :=
  @TensorOver B.toAC t

end OAI.NumberTheory.BSD.AC

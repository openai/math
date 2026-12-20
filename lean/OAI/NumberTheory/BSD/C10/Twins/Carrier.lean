module

public import OAI.NumberTheory.BSD.C10.DSL.Config
public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage

structure Carrier (L M : Stage) [L.Tensor] [M.Tensor] where
  F : AddFun L M
  [monoidal : F.Monoidal]
  piece : M.Obj

namespace Carrier
attribute [instance] monoidal

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

class Good : Prop where
  f_exact : P.F.Exact
  f_vol : P.F.Vol
  vol_piece : P.piece.vol = 1

attribute [instance] Good.f_exact Good.f_vol

@[implicit_reducible] def pow (I : Idx) : M.Obj :=
  Obj.tensor (fun _ : I => P.piece)

@[implicit_reducible] def functor (I : Idx) : AddFun L M :=
  (P.pow I).tensLeft.comp P.F

instance [P.Good] [M.TensorFlat] (I : Idx) : (P.functor I).Exact := by
  unfold functor
  infer_instance

@[implicit_reducible] def cube (I : Idx) (E : L.Obj) : M.Obj :=
  P.pow I ⊗ₒ P.F.obj E

def map (I : Idx) {E T : L.Obj} (f : E ⟶ₒ T) :
    P.cube I E ⟶ₒ P.cube I T :=
  (P.functor I).map f

def mapIso (I : Idx) {E T : L.Obj} (e : E ≅ₒ T) :
    P.cube I E ≅ₒ P.cube I T :=
  (P.functor I).mapIso e

theorem mapIso_hom (I : Idx) {E T : L.Obj} (e : E ≅ₒ T) :
    (P.mapIso I e).hom = P.map I e.hom := rfl

def prodIso (I : Idx) (E T : L.Obj) :
    P.cube I (E ×ₒ T) ≅ₒ P.cube I E ×ₒ P.cube I T :=
  (P.functor I).prodIso E T

def piIso (I : Idx) {ι : Type} [Finite ι] (E : ι → L.Obj) :
    P.cube I (L.pi E) ≅ₒ M.pi (fun i => P.cube I (E i)) :=
  (P.functor I).piIso E

def boost (I : Idx) (E T : L.Obj) :
    P.cube I E ⊗ₒ P.F.obj T ≅ₒ P.cube I (E ⊗ₒ T) :=
  ((P.pow I).assoc _ _).trans ((Obj.Iso.refl _).tens (P.F.tensIso E T).symm)

end Carrier
end OAI.NumberTheory.BSD.C10

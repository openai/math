module

public import OAI.NumberTheory.BSD.C03.Tensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage Obj HeckeWeil.AR

/-- A degree-stripped specialization. -/
structure Point (A : AC) [A.Tensor] where
  /-- Target complete category. -/
  D : Stage
  [full : D.Full]
  [bounded : D.Bounded]
  [tensor : D.Tensor]
  /-- Reduction functor. -/
  F : AddFun A.C D
  [monoidal : F.Monoidal]
  [rexact : F.RExact]
  /-- Choice of value on bundles. -/
  obj : A.Bundle → D.Obj
  link (B : A.Bundle) : F.Link B.obj (obj B)
  /-- Map bundle arrows to arrows between their chosen values. -/
  map {B B' : A.Bundle} (f : B ⟶ᵦ B') : obj B ⟶ₒ obj B'
  rel_map {B B' : A.Bundle} (f : B ⟶ᵦ B') :
    (link B).relHom (link B') f.obj (map f)
  /-- Monoidal structure comparison. -/
  tensIso (B B' : A.Bundle) : obj (B ⊗ᵦ B') ≅ₒ obj B ⊗ₒ obj B'
  tensIso_link (B B' : A.Bundle) :
    (link (B ⊗ᵦ B')).iso.trans (tensIso B B') =
      ((link B).tens (link B')).iso
  /-- Specialization of generic cuts. -/
  spec (B : A.Bundle) : B.Cut → (obj B).Cut
  vol_obj (B : A.Bundle) : (obj B).vol = B.rank
  len_spec (B : A.Bundle) (X : B.Cut) : len (spec B X) = len X
  respect {B B' : A.Bundle} (f : B ⟶ᵦ B') {X : B.Cut} {Y : B'.Cut} :
    f.fiber.map X ≤ Y → (map f).map (spec B X) ≤ spec B' Y
  vol_obj_tens (B : A.Bundle) (Z : D.Obj) :
    (obj B ⊗ₒ Z).vol = (obj B).vol * Z.vol
  vol_quot_tens (B : A.Bundle) (X : B.Cut) (Z : D.Obj) :
    ((spec B X).quot ⊗ₒ Z).vol = (spec B X).quot.vol * Z.vol
  vol_sub_tens (B : A.Bundle) (X : B.Cut) (Z : D.Obj) :
    ((spec B X).sub ⊗ₒ Z).vol = (spec B X).sub.vol * Z.vol
  map_spec_cyl (B B' : A.Bundle) (X : B.Cut) :
    (tensIso B B').hom.map (spec (B ⊗ᵦ B') (B'.fiber.tensRight.cut X)) =
      (obj B').tensRight.cut (spec B X)

namespace Point

attribute [instance] full bounded tensor monoidal rexact

variable {A : AC} [A.Tensor]

/-- Two cuts that specialize together. Equivalent to preservation
of the intersection. -/
def Rigid (P : A.Point) (B : A.Bundle) (X Y : B.Cut) : Prop :=
  P.spec B X ⊔ P.spec B Y = P.spec B (X ⊔ Y)

/-- Q inherits simultaneous-specialization facts from P. -/
def Inherits (Q P : A.Point) : Prop :=
  ∀ (B : A.Bundle) (X Y : B.Cut), P.Rigid B X Y → Q.Rigid B X Y

attribute [simp] vol_obj len_spec

end Point

/-- Generic point. -/
@[implicit_reducible] def genPoint (A : AC) [A.Tensor] : A.Point where
  D := A.G
  F := A.η
  obj B := B.fiber
  link B := B.link
  map f := f.fiber
  rel_map f := f.comm
  tensIso _ _ := .refl _
  tensIso_link _ _ := rfl
  spec _ X := X
  vol_obj _ := rfl
  len_spec _ _ := rfl
  respect _ _ _ h := h
  vol_obj_tens _ _ := TensorVol.vol_tens _ _
  vol_quot_tens _ _ _ := TensorVol.vol_tens _ _
  vol_sub_tens _ _ _ := TensorVol.vol_tens _ _
  map_spec_cyl _ _ _ := Hom.id_map _

end OAI.NumberTheory.BSD.AC

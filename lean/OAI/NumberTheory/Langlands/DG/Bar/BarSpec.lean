module

public import OAI.NumberTheory.Langlands.DG.Data

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Bar

/-- Specification of an ordinary (unreduced, unnormalized) bar construction. -/
structure Raw (C : DGCat.{0}) where
  shape : ShapeData C.Obj
  eta : MCData shape.out C (fun X => X)
  cons {X Y Z} : C.hom Y Z →ₗ[ℚ] shape.out.edge X Y →ₗ[ℚ] shape.out.edge X Z

namespace Raw

variable {C : DGCat.{0}} (B : Raw C)

abbrev K := B.shape.out
abbrev e : Diag B.K C := B.eta.out

def single {X Y} : C.hom X Y →ₗ[ℚ] B.K.edge X Y := B.cons.flip (B.K.point X)

def consDuo {X Y Z} (f : C.hom Y Z) : B.K.duo X Y →ₗ[ℚ] B.K.duo X Z :=
  Gr.foldDuo fun _ => LinearMap.llcomp ℚ _ _ _ B.K.join (B.cons f)

structure Laws : Prop where
  cons_deg {X Y Z i j} {f : C.hom Y Z} {a : B.K.edge X Y} :
    Deg i f → Deg j a → Deg (i-1+j) (B.cons f a)
  eps_cons {X Y Z} (f : C.hom Y Z) (a : B.K.edge X Y) : B.K.eps (B.cons f a) = 0
  delta_cons {X Y Z} (f : C.hom Y Z) (a : B.K.edge X Y) :
    B.K.delta (B.cons f a) =
      B.K.join (B.K.point Z) (B.cons f a) + B.consDuo f (B.K.delta a)
  d_single {X Y} (f : C.hom X Y) :
    (B.K.edge X Y).d (B.single f) = -B.single ((C.hom _ _).d f)
  d_cons {W X Y Z i} {f : C.hom Y Z} (hf : Deg i f) (g : C.hom X Y) (a : B.K.edge W X) :
    (B.K.edge W Z).d (B.cons f (B.cons g a)) =
      -B.cons ((C.hom _ _).d f) (B.cons g a) -
        sign i • B.cons f ((B.K.edge _ _).d (B.cons g a)) +
        sign i • B.cons (C.comp f g) a
  eta_single {X Y} (f : C.hom X Y) : B.e.on (B.single f) = f
  eta_cons {X Y Z} (f : C.hom Y Z) (a : B.K.edge X Y) (h : B.K.eps a = 0) :
    B.e.on (B.cons f a) = 0

  marked_of {X Y} (a : B.K.edge X Y) (h : B.K.Arrow a)
      (ha : IsIso (B.e.arm h)) : B.K.marked a
  ind (P : ∀ X Y, B.K.edge X Y → Prop) :
    (∀ X (q : ℚ), P X X (q • B.K.point X)) →
    (∀ X Y a b, P X Y a → P X Y b → P X Y (a+b)) →
    (∀ X Y Z i (f : C.hom Y Z) (a : B.K.edge X Y),
      Deg i f → P X Y a → P X Z (B.cons f a)) →
    ∀ X Y a, P X Y a
  repr (K : Shape) :
    Function.Bijective (fun r : K.Hom B.K => (r.pull C).obj B.e)

end Raw

def Spec (C : DGCat.{0}) : Prop := ∃ B : Raw C, B.Laws

end Bar
end OAI.NumberTheory.Langlands.DG

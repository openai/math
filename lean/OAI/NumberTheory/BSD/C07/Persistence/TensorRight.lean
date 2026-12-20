module

public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Amplifying a place-map on the right
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

open ShaFiniteness Stage Obj

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
variable (M : V.Map V') (J J' : A'.Bundle)

@[implicit_reducible]
def tensorRight : V.Map V' where
  F := J.tensRight.comp M.F
  place p := ((V'.place p).placeLink_tensRight J).comp (M.place p)

/-- Link for the amplified map. Root (identity on objects and on fibers);
we identify its target bundle literally with the tensor product. -/
@[implicit_reducible]
def tensorRightLink (X : A.Bundle) :
    (M.tensorRight J).F.Link X (M.F.bundle X ⊗ᵦ J) where
  obj := (J.tensRight.C.comp M.F.C).root X.obj
  fiber := (J.tensRight.G.comp M.F.G).root X.fiber
  comm := by
    rw [AddFun.root_comp, AddFun.root_comp]
    exact ((J.tensRightLink _).comp (M.F.root X)).comm

lemma tensorRightLink_eq (X : A.Bundle) :
    M.tensorRightLink J X = (J.tensRightLink _).comp (M.F.root X) :=
  AC.Map.Link.ext (AddFun.root_comp J.tensRight.C M.F.C X.obj)

/-- Link on reductions. -/
abbrev tensorRightRed (p : pr) (t : ℝ) (X : A.Bundle) :=
  (M.tensorRightLink J X).red ((M.tensorRight J).place p).bare t

variable (p : pr) (t : ℝ)

lemma tensorRightRed_proj (X : A.Bundle) :
    (M.tensorRightRed J p t X).iso.hom ∘ₒ
        (M.tensorRight J).F.C.map ((V.place p).proj t X.obj) =
      (V'.place p).proj t (M.F.bundle X ⊗ᵦ J).obj :=
  (((M.tensorRight J).place p).bare.proj t (M.tensorRightLink J X).obj).comm

variable {J J'} (g : J ⟶ᵦ J')

@[implicit_reducible]
private def σ (Z : A.C.Obj) :
    (M.tensorRight J).F.C.obj Z ⟶ₒ (M.tensorRight J').F.C.obj Z :=
  (M.F.C.obj Z).id ⊗ₕ g.obj

private lemma natural {Z W : A.C.Obj} (f : Z ⟶ₒ W) :
    σ M g W ∘ₒ (M.tensorRight J).F.C.map f =
      (M.tensorRight J').F.C.map f ∘ₒ σ M g Z :=
  (Hom.tens_comp_tens _ g.obj (M.F.C.map f) J.obj.id).trans
    (Hom.tens_comp_tens (M.F.C.map f) J'.obj.id (M.F.C.obj Z).id g.obj).symm

private lemma iso_natural (X : A.Bundle) :
    (M.tensorRightRed J' p t X).iso.hom ∘ₒ σ M g _ =
      ((M.F.bundle X).id ⊗ₕᵦ g).red (V'.place p) t ∘ₒ
        (M.tensorRightRed J p t X).iso.hom := by
  apply (Hom.cancel_right ((M.tensorRight J).F.C.map_surjective
    ((V.place p).proj_surjective t X.obj))).mp
  rw [Hom.assoc, natural, ← Hom.assoc, tensorRightRed_proj,
      Hom.assoc, tensorRightRed_proj]
  exact ((V'.place p).red_map_comp_proj t (σ M g X.obj)).symm

/-- Maps induced on reductions are natural in the spectator. -/
theorem tensorRightRed_natural {X Y : A.Bundle}
    (f : (V.place p).R t X ⟶ₒ (V.place p).R t Y) :
    ((M.F.bundle Y).id ⊗ₕᵦ g).red (V'.place p) t ∘ₒ
        (M.tensorRightRed J p t X).map (M.tensorRightRed J p t Y) f =
      (M.tensorRightRed J' p t X).map (M.tensorRightRed J' p t Y) f ∘ₒ
        ((M.F.bundle X).id ⊗ₕᵦ g).red (V'.place p) t := by
  apply (Hom.cancel_right (M.tensorRightRed J p t X).iso.surjective).mp
  rw [Hom.assoc, ← ((M.tensorRightRed J p t X).rel_map _ f).comm,
    ← Hom.assoc, ← iso_natural, Hom.assoc, natural, ← Hom.assoc,
    ((M.tensorRightRed J' p t X).rel_map _ f).comm, Hom.assoc,
    iso_natural]
  rfl

end OAI.NumberTheory.BSD.PlaceEnv.Map

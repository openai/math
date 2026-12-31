module

public import OAI.NumberTheory.Langlands.DG.Left.Orbit
public import OAI.NumberTheory.Langlands.DG.Left.RepPull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat lin

theorem y_hom_eval (C : DGCat.{0}) {i j} (f : i ⟶ j) :
    H 0 ((C.y.obj i.op).h.map f) (C.yId i) = C.asExt f := by
  have e := C.y_id_action (C.asExt f)
  rw [show add_zero (0:ℤ) = zero_add (0:ℤ) by rfl, appH_hom] at e
  exact e

private theorem map_eval {A B C : DGCat.{0}} (S : Bia A B C)
    {a a' : A.Obj} {b b' : B.Obj} (f : a ⟶ a') (g : b ⟶ b') :
    H 0 ((S.bpost (C.y.obj (S.obj a b).op)).map f g) (C.yId (S.obj a b)) =
      C.asExt (S.map f g) := by
  rw [Bia.bpost_map]
  exact y_hom_eval C (S.map f g)

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]
variable {C : DGCat.{0}} (S : Bia (lin A) (lin B) C)
  (a : A) (b : B)

def mapGrid (a' : A) (b' : B) (f : a ⟶ a') (g : b ⟶ b') :
    (C.hom (S.obj a b) (S.obj a' b')).H 0 :=
  C.asExt (S.map ((ι A).map f) ((ι B).map g))

theorem orbit_grid (a' : A) (b' : B) :
    orbit (S.bpost (C.y.obj (S.obj a b).op)) a b (C.yId _) a' b' =
      mapGrid S a b a' b' := by
  funext f g
  exact map_eval S (a := a) (b := b) (a' := a') (b' := b') ((ι A).map f) ((ι B).map g)

theorem rep_bia (h : ∀ a b a' b',
    BasisOrbit (C.hom (S.obj a b) (S.obj a' b')) (mapGrid S a b a' b')) :
    RepPull (Obj.barMap S) := by
  rintro ⟨a,b⟩
  refine ⟨_,_,C.y_rep (S.obj a b),?_⟩
  refine rep_orbit (S.bpost (C.y.obj (S.obj a b).op)) a b (C.yId (S.obj a b)) ?_
  intro a' b'
  erw [orbit_grid]
  exact h a b a' b'

end Left
end OAI.NumberTheory.Langlands.DG

module

public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Distributing tensor over biproducts: naturality and transport
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D : Stage} {ι : Type} [Finite ι] [C.Tensor] [D.Tensor]
variable {X X' Y Y' Z Z' : C.Obj} {A A' : ι → C.Obj}

namespace Obj

omit [C.Tensor] in
private lemma eval_sq_aux (f : ∀ i, A i ⟶ₒ A' i) (i : ι) :
    Sq (eval A i) (eval A' i) (Hom.piMap f) (f i) := ⟨rfl⟩

lemma piTens_sq (f : ∀ i, A i ⟶ₒ A' i) (g : X ⟶ₒ X') :
    Sq (piTens A X).hom (piTens A' X').hom
      (Hom.piMap f ⊗ₕ g) (Hom.piMap fun i => f i ⊗ₕ g) :=
  Sq.of_apply fun x => funext fun i => ((eval_sq_aux f i).tens (.vid g)).w_apply x

lemma tensPi_sq (f : X ⟶ₒ X') (g : ∀ i, A i ⟶ₒ A' i) :
    Sq (tensPi X A).hom (tensPi X' A').hom
      (f ⊗ₕ Hom.piMap g) (Hom.piMap fun i => f ⊗ₕ g i) :=
  Sq.of_apply fun x => funext fun i => ((Sq.vid f).tens (eval_sq_aux g i)).w_apply x

omit [C.Tensor] in
private lemma fst_sq_aux (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    Sq (fst X Y) (fst X' Y') (f.prodMap g) f := ⟨rfl⟩

omit [C.Tensor] in
private lemma snd_sq_aux (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    Sq (snd X Y) (snd X' Y') (f.prodMap g) g := ⟨rfl⟩

lemma prodTens_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    Sq (prodTens X Y Z).hom (prodTens X' Y' Z').hom
      (f.prodMap g ⊗ₕ h) ((f ⊗ₕ h).prodMap (g ⊗ₕ h)) :=
  Sq.of_apply fun x => Prod.ext
    (((fst_sq_aux f g).tens (.vid h)).w_apply x)
    (((snd_sq_aux f g).tens (.vid h)).w_apply x)

lemma tensProd_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    Sq (tensProd X Y Z).hom (tensProd X' Y' Z').hom
      (f ⊗ₕ g.prodMap h) ((f ⊗ₕ g).prodMap (f ⊗ₕ h)) :=
  Sq.of_apply fun x => Prod.ext
    (((Sq.vid f).tens (fst_sq_aux g h)).w_apply x)
    (((Sq.vid f).tens (snd_sq_aux g h)).w_apply x)

end Obj

namespace AddFun.Link

variable {F : AddFun C D} [F.Monoidal]
variable {x y z : D.Obj} {a : ι → D.Obj}

@[xfer] lemma rel_piTens (l : ∀ i, F.Link (A i) (a i)) (m : F.Link X x) :
    ((pi l).tens m).relIso (pi fun i => (l i).tens m) (piTens A X) (piTens a x) := by
  apply rel_into_pi
  intro i
  exact (rel_eval l i).tens m.rel_id

@[xfer] lemma rel_tensPi (l : F.Link X x) (m : ∀ i, F.Link (A i) (a i)) :
    (l.tens (pi m)).relIso (pi fun i => l.tens (m i)) (tensPi X A) (tensPi x a) := by
  apply rel_into_pi
  intro i
  exact l.rel_id.tens (rel_eval m i)

variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

@[xfer] lemma rel_prodTens :
    ((l.prod m).tens n).relIso ((l.tens n).prod (m.tens n))
      (prodTens X Y Z) (prodTens x y z) := by
  apply rel_into_prod
  · exact (l.rel_fst m).tens n.rel_id
  · exact (l.rel_snd m).tens n.rel_id

@[xfer] lemma rel_tensProd :
    (l.tens (m.prod n)).relIso ((l.tens m).prod (l.tens n))
      (tensProd X Y Z) (tensProd x y z) := by
  apply rel_into_prod
  · exact l.rel_id.tens (m.rel_fst n)
  · exact l.rel_id.tens (m.rel_snd n)

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage

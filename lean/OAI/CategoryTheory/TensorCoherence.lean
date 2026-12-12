import OAI.CategoryTheory.DGCat.Basic

/-!
Tensor associators, unitors and braidings satisfy the coherence identities on bigraded complexes and
DG functors.
-/

/-! ## Symmetric coherence laws of strict tensor of `DGCategory` -/

namespace OAI.CategoryTheory

open OAI.Algebra.BigradedComplex BigradedDG LinearMap
noncomputable section
namespace BigradedDG.Tensor
variable (X Y Z W : Cochain)
local infixr:88 " ◎ " => CochainMap.comp
lemma pentagon :
  ((assocIso X Y (tensor Z W)).hom ◎ (assocIso (tensor X Y) Z W).hom) =
    (Tensor.map X.id (assocIso Y Z W).hom ◎ ((assocIso X (tensor Y Z) W).hom ◎
          (Tensor.map (assocIso X Y Z).hom W.id))) := by
  refine CochainMap.eq_of_apply_eq ?_
  intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add, *]
  | _prod x w =>
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp only [map_add,add_apply,CochainMap.map_add , *]
    | _prod x y =>
      induction x using Tensor.induction with
      | _zero => simp
      | _add => simp only [map_add,add_apply,CochainMap.map_add , *]
      | _prod x u =>
        simp only [CochainMap.comp_apply, Tensor.map_prod, assocIso_prod, CochainMap.id_apply]

lemma triangle :
  (Tensor.map X.id (DGCat.TensorUnit.leftUnitorIso Y).hom ◎
    (assocIso X DGCat.TensorUnit.scalarComplex Y).hom) = Tensor.map (DGCat.TensorUnit.rightUnitorIso X).hom Y.id := by
  refine CochainMap.eq_of_apply_eq ?_
  intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add , *]
  | _prod x y =>
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp only [map_add,add_apply,CochainMap.map_add , *]
    | _prod x c =>
      change (product X Y).e x ((c : ℂ) • y) = (map (DGCat.TensorUnit.rightUnitorIso X).hom Y.id) _
      rw [Tensor.map_prod, DGCat.TensorUnit.rightUnitor_hom X x c, map_smul, map_smul,
          LinearMap.smul_apply]
      rfl

lemma hexa :
  ((assocIso Y Z X).hom ◎ (Tensor.symmH X (tensor Y Z) ◎ (assocIso X Y Z).hom)) =
    (Tensor.map Y.id (symmH X Z) ◎ ((assocIso Y X Z).hom ◎ (Tensor.map (symmH X Y) Z.id))) := by
  refine CochainMap.eq_of_apply_eq ?_
  intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add , *]
  | _prod x z =>
    induction x using Tensor.ind with
    | ha => simp only [map_add,add_apply,CochainMap.map_add , *]
    | hp x y i j h k =>
      induction z using Z.cx.toGrading.induction with
      | A => simp only [map_add,CochainMap.map_add , *]
      | H w z hz =>
        simp only [CochainMap.comp_apply, assocIso_prod, Tensor.map_prod, CochainMap.id_apply]
        rw [symmH_eq _ _ h ((product _ _).deg k hz), symmH_eq _ _ h k, CochainMap.map_smul,
            map_smul, LinearMap.smul_apply,
          CochainMap.map_smul, assocIso_prod Y X y x z, CochainMap.map_smul, Tensor.map_prod, symmH_eq _ _ h hz]
        simp only [koszulSign_add, smul_smul, map_smul, assocIso_prod, CochainMap.id_apply]

end BigradedDG.Tensor
namespace DGCat.DGFunctor

variable {A B C D E G : DGCategory}
open BigradedDG.Tensor
local infixr:88 " ◎ " => DGFunctor.comp
local infixl:75 " ⁑ " => DGFunctor.tensor
open TensorUnit
open LinearMap

theorem pentagon (A B C D) :
    (associator A B (C.tensor D)).comp (associator (A.tensor B) C D) =
    (DGFunctor.tensor (DGFunctor.id A) (associator B C D)).comp ((associator A (B.tensor C) D).comp
        (DGFunctor.tensor (associator A B C) (DGFunctor.id D))) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.pentagon _ _ _ _

theorem triangle (A B) :
    (DGFunctor.tensor (DGFunctor.id A) (leftUnitor B)).comp (associator A oneObj B) =
    (DGFunctor.tensor (rightUnitor A) (DGFunctor.id B)) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.triangle _ _

theorem hexagon (A B C : DGCategory) :
    (associator B C A).comp ((braiding A (B.tensor C)).comp (associator A B C)) =
     (DGFunctor.tensor (DGFunctor.id B) (braiding A C)).comp ((associator B A C).comp
         (DGFunctor.tensor (braiding A B) (DGFunctor.id C))) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.hexa _ _ _

end DGCat.DGFunctor

namespace BigradedDG.Tensor
open DGCat.TensorUnit
variable {X Y Z W U V : Cochain} (f : Hom X Y) (g : Hom U V) (t : Hom Z W)
local infixr:88 " ◎ " => CochainMap.comp

lemma pent_nat :
  (assocIso Y V W).hom ◎ Tensor.map (Tensor.map f g) t =
   Tensor.map f (Tensor.map g t) ◎ (assocIso X U Z).hom := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add , *]
  | _prod x z =>
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
    | _prod x y => simp only [CochainMap.comp_apply,Tensor.map_prod,assocIso_prod]

lemma swap_nat : Tensor.symmH Y V ◎ Tensor.map f g = Tensor.map g f ◎ Tensor.symmH X U := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using Tensor.ind with
  | hp x y i j h k =>
    simp only [CochainMap.comp_apply, Tensor.map_prod]
    erw [symmH_eq _ _ (f.preservesDegree h) (g.preservesDegree k), symmH_eq _ _ h k]
    simp only [CochainMap.map_smul, Tensor.map_prod]
    rfl
  | ha => simp only [CochainMap.map_add , *]

lemma lu_nat :
    (leftUnitorIso Y).hom ◎ Tensor.map scalarComplex.id f = f ◎ (leftUnitorIso X).hom := by
  apply CochainMap.eq_of_apply_eq; intro t
  induction t using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add , *]
  | _prod x y =>
    change (x : ℂ) • f y = f ((x : ℂ) • y)
    rw [CochainMap.map_smul]

lemma ru_nat :
    (rightUnitorIso Y).hom ◎ Tensor.map f scalarComplex.id = f ◎ (rightUnitorIso X).hom := by
  apply CochainMap.eq_of_apply_eq; intro t
  induction t using Tensor.induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add , *]
  | _prod x y =>
    change (rightUnitorIso Y).hom ((product Y scalarComplex).e (f x) y) =
      f ((rightUnitorIso X).hom _)
    rw [rightUnitor_hom, rightUnitor_hom X x y, CochainMap.map_smul]

end BigradedDG.Tensor

namespace DGCat.DGFunctor

open TensorUnit
variable {A B C D E H : DGCategory} (F : DGFunctor A B) (L : DGFunctor C D) (R : DGFunctor E H)
local infixr:88 " ◎ " => DGFunctor.comp

lemma braiding_natural : (braiding _ _) ◎ (F.tensor L) = (L.tensor F) ◎ (braiding _ _) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.swap_nat _ _

lemma associator_natural :
    (associator _ _ _) ◎ ((F.tensor L).tensor R) = (F.tensor (L.tensor R)) ◎
      (associator _ _ _) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.pent_nat _ _ _

lemma leftUnitor_natural :
    (leftUnitor _ ) ◎ (DGFunctor.tensor (id oneObj) F) = F ◎ (leftUnitor _) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.lu_nat _

lemma rightUnitor_natural :
    (rightUnitor _) ◎ (DGFunctor.tensor F (id oneObj)) = F ◎ (rightUnitor _) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  exact Tensor.ru_nat _

lemma comp_assoc (F : DGFunctor D E) (L : DGFunctor E H) (R : DGFunctor C D) :
    (L ◎ F) ◎ R = L ◎ (F ◎ R) := by
  refine ext' rfl fun a b => heq_of_eq ?_; exact CochainMap.eq_of_apply_eq fun _ => rfl

@[simp] lemma id_comp : id _ ◎ F = F := ext' rfl fun _ _ => heq_of_eq <| CochainMap.eq_of_apply_eq fun _ => rfl

@[simp] lemma comp_id : F ◎ id _ = F := ext' rfl fun _ _ => heq_of_eq <| CochainMap.eq_of_apply_eq fun _ => rfl

private lemma inv_unique {e : DGFunctor A B} {f k : DGFunctor B A} (h : id _ = e ◎ f)
    (g : k ◎ e = id _) :
    f = k := by
  calc f = (id _ ◎ f) := (id_comp f).symm
       _ = k ◎ e ◎ f := by rw [← comp_assoc, g]
       _ = k := by rw [← h,comp_id]

private lemma triple_comp_rightInverse {M N P S : DGCategory} {e : DGFunctor M N}
    {f : DGFunctor N P} {g : DGFunctor P S} {ε η γ}
    (p : g ◎ γ = id S) (q : f ◎ η = id P) (r : e ◎ ε = id N) :
    (g ◎ f ◎ e) ◎ (ε ◎ η ◎ γ) = id S := by

  rw [comp_assoc, comp_assoc, ← comp_assoc ε e (η ◎ γ), r, id_comp, ← comp_assoc η f γ, q, id_comp,
      p
  ]

lemma hexagon_inv (A B C : DGCategory) :
    (associatorInv C A B).comp ((braiding (A.tensor B) C).comp (associatorInv A B C)) =
     (DGFunctor.tensor (braiding A C) (id B)).comp ((associatorInv A C B).comp
         (DGFunctor.tensor (id A) (braiding B C))) := by
  apply inv_unique (e := associator A B C ◎ ((braiding C _).comp (associator C A B)))
  · exact (triple_comp_rightInverse (associator_associatorInv ..) (braiding_braiding ..)
        (associator_associatorInv ..)).symm
  · rw [hexagon]
    apply triple_comp_rightInverse _ _ _
    · rw [tensor_comp, braiding_braiding, id_comp, tensor_id]
    · exact associatorInv_associator ..
    · rw [tensor_comp, braiding_braiding, id_comp, tensor_id]

end DGCat.DGFunctor

end

end OAI.CategoryTheory

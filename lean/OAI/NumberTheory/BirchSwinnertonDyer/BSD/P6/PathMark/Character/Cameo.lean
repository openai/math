module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Family
public import Mathlib.CategoryTheory.SingleObj

/-!
Bundle on the single-object category via a group action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open VRep

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
abbrev still (C : Type u) [Category.{v} C] (S : QP ℚ) :=
  (Functor.const C).obj S

namespace Cameo

variable {S : QP ℚ}


variable {G : Type} [Group G] {r : ℕ} (e : G ≃* Aut (VB.free S (Fin r)))

@[instance_reducible]
def diagram : SingleObj G ⥤ VB S where
  obj _ := VB.free S (Fin r)
  map f := (e f).hom
  map_id _ := by change (e 1).hom = _; rw [map_one]; rfl
  map_comp f g := by
    change (e ((g:G)*(f:G))).hom = _
    rw [map_mul]; rfl

@[instance_reducible]
def bare : VRep (still (SingleObj G) S) :=
  system (diagram e) (fun f => inferInstanceAs (IsIso (e f).hom))

theorem rank : (bare e).Rank r :=
  fun _ => by change (VB.free S (Fin r)).Rank r; simpa using VB.free_rank S (Fin r)

variable {F : VRep (still C S)}

private abbrev tile (F : VRep (still C S)) (i : C) : VB S := F.obj i

private abbrev arrow (F : VRep (still C S)) {i j : C} (f : i ⟶ j) : tile F i ⟶ tile F j :=
  F.arrow f

private abbrev along (t : ∀ i, tile F i ≅ VB.free S (Fin r)) {i j : C} (f : i ⟶ j) :
    Aut (VB.free S (Fin r)) :=
  (t i).symm ≪≫ asIso (arrow F f) ≪≫ t j


private def key (t : ∀ i, tile F i ≅ VB.free S (Fin r)) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map f := e.symm (along t f)
  map_id i := by
    change _ = (1 : G)
    rw [← map_one e.symm]
    congr 1
    ext
    change (t i).inv ≫ arrow F (𝟙 i) ≫ (t i).hom = 𝟙 _
    rw [show arrow F (𝟙 i) = 𝟙 _ from F.map_id i (𝟙 _),
      Category.id_comp,Iso.inv_hom_id]
  map_comp {i j k} f g := by
    change _ = e.symm _ * e.symm _
    rw [← map_mul]
    congr 1
    ext
    change (t i).inv ≫ arrow F (f ≫ g) ≫ (t k).hom =
      ((t i).inv ≫ arrow F f ≫ (t j).hom) ≫ (t j).inv ≫ arrow F g ≫ (t k).hom
    rw [show arrow F (f ≫ g) = arrow F f ≫ arrow F g from
      F.map_comp f g (𝟙 _) _ _ rfl rfl]
    simp


theorem presents (h : ∀ i, Nonempty (F.obj i ≅ VB.free S (Fin r))) :
    ∃ K : C ⥤ SingleObj G, Nonempty (F ≅ (bare e).pre K) := by
  let t (i) : tile F i ≅ VB.free S (Fin r) := (h i).some
  refine ⟨key e t,⟨ofArrows _ _ t ?_⟩⟩
  intro i j f
  change arrow F f ≫ (t j).hom = (t i).hom ≫ (e (e.symm (along t f))).hom
  rw [e.apply_symm_apply]
  exact (Iso.hom_inv_id_assoc (t i) _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cameo

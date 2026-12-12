import OAI.CategoryTheory.DG.MarkedTensor
import OAI.CategoryTheory.DG.Multimap

/-!
Fixing all but one input of a supported map gives a unary operation whose evaluation commutes with
substitution.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

def MarkedDG.objectLabels : LaxLabels.{0} MarkedDG where
  obj := MarkedDG.Obj
  map f := f.obj
  map_id _ := rfl
  map_comp _ _ _ := rfl
  unit := ()
  pair := Prod.mk
  map_tensor _ _ _ _ := rfl
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl
  flip _ _ := rfl

lemma MarkedDG.objectLabels_map {X Y : MarkedDG} (f : X ⟶ Y) (x : X.Obj) :
    MarkedDG.objectLabels.map f x = f.obj x := rfl

namespace Multimap

variable {I K : Type} [Finite I] {X T : I → MarkedDG} {Y Z : MarkedDG}

def obj (q : Multimap X Y) (x : ∀ i, (X i).Obj) : Y.Obj :=
  q.eval MarkedDG.objectLabels x

@[scoped simp] theorem post_obj (q : Multimap X Y) (g : Y ⟶ Z) (x : ∀ i, (X i).Obj) :
    (q.post g).obj x = g.obj (q.obj x) :=
  q.post_eval g MarkedDG.objectLabels x

@[scoped simp] theorem pre_obj (q : Multimap X Y) (f : ∀ i, T i ⟶ X i) (x : ∀ i, (T i).Obj) :
    (q.pre f).obj x = q.obj (fun i => (f i).obj (x i)) :=
  q.pre_eval f MarkedDG.objectLabels x

@[scoped simp] theorem unary_obj {U : Unit → MarkedDG} (q : Multimap U Y) (x : (U ()).Obj) :
    q.unary.obj x = q.obj (fun _ => x) :=
  q.unary_eval (F := MarkedDG.objectLabels) x

@[scoped simp] theorem binary_obj {B : Bool → MarkedDG} (q : Multimap B Y)
    (x : (B false).Obj) (y : (B true).Obj) :
    q.binary.obj (x, y) = q.obj (binaryFamily x y) :=
  q.binary_eval (F := MarkedDG.objectLabels) x y

end Multimap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

universe w
namespace LaxLabels

variable (F : LaxLabels.{w} MarkedDG) {X Y : MarkedDG}

def labelOfObj (x : X.Obj) : F.obj X := F.map (X.point x) F.unit

lemma map_labelOfObj (f : X ⟶ Y) (x : X.Obj) :
    F.map f (F.labelOfObj x) = F.labelOfObj (f.obj x) := by
  unfold labelOfObj
  have e : X.point x ≫ f = Y.point (f.obj x) := MarkedDG.point_ext rfl
  rw [← F.map_comp, e]

lemma unit_labelOfObj : F.unit = F.labelOfObj () := by
  unfold labelOfObj
  rw [show (𝟙_ MarkedDG).point () = 𝟙 _ from MarkedDG.point_ext rfl, F.map_id]

lemma pair_labelOfObj (x : X.Obj) (y : Y.Obj) :
    F.pair (F.labelOfObj x) (F.labelOfObj y) = F.labelOfObj (X := X ⊗ Y) (x, y) := by
  unfold labelOfObj
  have u : F.pair F.unit F.unit = F.map (λ_ (𝟙_ MarkedDG)).inv F.unit := by
    calc
      _ = F.map (λ_ (𝟙_ MarkedDG)).inv (F.map (λ_ _).hom (F.pair F.unit F.unit)) := by
        rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
      _ = _ := by rw [F.left]
  rw [← F.map_tensor, u, ← F.map_comp]
  congr 1
  exact MarkedDG.point_ext rfl

variable {I : Type} {R : SubsetDiagram I MarkedDG}

def labelInput (a : MarkedDG.objectLabels.Input R) : F.Input R where
  get s := F.labelOfObj (a.get s)
  unit := (F.map_labelOfObj _ _).trans (unit_labelOfObj F).symm
  decompose p := by
    rw [map_labelOfObj, pair_labelOfObj]
    exact congrArg F.labelOfObj (a.decompose p)

lemma eval_labelInput (a : MarkedDG.objectLabels.Input R) (q : SupportedMap R X) :
    q.eval (F.labelInput a) = F.labelOfObj (q.eval a) :=
  F.map_labelOfObj q.map _

lemma labelInput_of_family [Finite I] {u : I → MarkedDG} (B : IndexedTensor u)
    (x : ∀ i, (u i).Obj) :
    B.input (fun i => F.labelOfObj (x i)) = F.labelInput (B.input x) := by
  apply B.input_ext
  intro i
  simp [F.eval_labelInput]

end LaxLabels

namespace SupportedMap

variable {I : Type} [Finite I] {u : I → MarkedDG} {Y : MarkedDG}

lemma evalLabels_constObj (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (F : LaxLabels.{w} MarkedDG)
    (x : ∀ i, (u i).Obj) :
    q.evalLabels F (fun i => F.labelOfObj (x i)) = F.labelOfObj
      (q.evalLabels MarkedDG.objectLabels x) := by
  rw [evalLabels, F.labelInput_of_family, F.eval_labelInput]

/-- Constant expression. -/
def constObj (u : I → MarkedDG) (y : Y.Obj) : SupportedMap (IndexedTensor.choose u).diagram Y :=
  (SupportedMap.unit _).post (Y.point y)

lemma constObj_support (y : Y.Obj) : (constObj u y).support = ∅ := rfl

lemma constObj_evalLabels (y : Y.Obj) (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (u i)) :
    (constObj u y).evalLabels F x = F.labelOfObj y := by
  simp [constObj, evalLabels, LaxLabels.labelOfObj]

lemma eq_constObj (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) (h : q.support = ∅) :
    q = constObj u (q.evalLabels MarkedDG.objectLabels x) := by
  apply ext_evalLabels
  intro F z
  rw [constObj_evalLabels, ← q.evalLabels_constObj]
  apply evalLabels_congr
  simp [h]

end SupportedMap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.SupportedMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Set Function

universe w

variable {I : Type} {u : I → MarkedDG} {Y : MarkedDG} {F : LaxLabels.{w} MarkedDG}

abbrev unaryTensor (X : MarkedDG) := IndexedTensor.choose (fun _ : Unit => X)

open scoped Classical in
def slotInput (x : ∀ i, (u i).Obj) (i k : I) : SupportedMap (unaryTensor (u i)).diagram (u k) :=
  update (fun k => constObj _ (x k)) i ((unaryTensor (u i)).var ()) k

lemma slotInput_self (x : ∀ i, (u i).Obj) (i : I) :
    slotInput x i i = (unaryTensor (u i)).var () := by
  simp [slotInput]

lemma slotInput_of_ne (x : ∀ i, (u i).Obj) {i k : I} (h : k ≠ i) :
    slotInput x i k = constObj _ (x k) := by
  simp [slotInput, h]

lemma memSupport_slotInput (x : ∀ i, (u i).Obj) (i k : I) :
    () ∈ (slotInput x i k).support ↔ k = i := by
  obtain rfl|ne := eq_or_ne k i
  · rw [slotInput_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [slotInput_of_ne _ ne]; exact iff_of_false id ne

lemma disjointSupports_slotInput (x : ∀ i, (u i).Obj) (i : I) :
    DisjointSupports (slotInput x i) := by
  intro k l n
  rw [Set.disjoint_left]
  intro _ hk hl
  exact n (((memSupport_slotInput ..).mp hk).trans ((memSupport_slotInput ..).mp hl).symm)

lemma constObj_ext {i : I} {f g : u i ⟶ Y} (x : ∀ i, (u i).Obj)
    (h : ∀ (F : LaxLabels.{1} MarkedDG) (z : ∀ i, F.obj (u i)),
      (∀ k, k ≠ i → z k = F.labelOfObj (x k)) → F.map f (z i) = F.map g (z i)) :
    f = g := by
  classical
  apply Multimap.atom_ext
  intro F a
  simpa using h F (update (fun k => F.labelOfObj (x k)) i a) (fun k n => by simp [n])

variable [Finite I]

def withSlot (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) (i : I) : SupportedMap (unaryTensor (u i)).diagram Y :=
  (IndexedTensor.choose u).substitute _ (disjointSupports_slotInput x i) q

lemma withSlot_full (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) {i : I} (m : i ∈ q.support) :
    (q.withSlot x i).support = univ := by
  ext ⟨⟩; simp [withSlot, memSupport_slotInput, m]

def specialize (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) {i : I} (m : i ∈ q.support) :
    u i ⟶ Y :=
  (Multimap.ofSupportedMap _ (q.withSlot_full x m)).unary

lemma specialize_evalLabels (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) {i : I} (m : i ∈ q.support) (z : ∀ i, F.obj (u i))
    (h : ∀ k, k ≠ i → z k = F.labelOfObj (x k)) :
    F.map (q.specialize x m) (z i) = q.evalLabels F z := by
  rw [specialize, Multimap.unary_eval, Multimap.ofSupportedMap_eval]
  change (q.withSlot x i).evalLabels _ _ = _
  rw [withSlot, sub_evalLabels]
  apply evalLabels_congr
  intro k _
  obtain rfl|ne := eq_or_ne k i
  · rw [slotInput_self, var_evalLabels]
  · rw [slotInput_of_ne _ ne, constObj_evalLabels, h k ne]

lemma specialize_obj (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (x : ∀ i, (u i).Obj) {i : I} (m : i ∈ q.support) :
    (q.specialize x m).obj (x i) = q.evalLabels MarkedDG.objectLabels x :=
  specialize_evalLabels (F := MarkedDG.objectLabels) q x m x (fun _ _ => rfl)

@[reassoc] lemma CommSquare.specialize {u' : I → MarkedDG} {Y' : MarkedDG}
    {q : SupportedMap (IndexedTensor.choose u).diagram Y} {r : SupportedMap
        (IndexedTensor.choose u').diagram Y'}
    {f : ∀ i, u i ⟶ u' i} {g : Y ⟶ Y'}
    (h : q.CommSquare r f g)
    (x : ∀ i, (u i).Obj) {i : I} (m : i ∈ q.support) :
    q.specialize x m ≫ g = f i ≫ r.specialize (fun k => (f k).obj (x k)) (h.support ▸ m) := by
  apply constObj_ext x
  intro F z e
  rw [F.map_comp, F.map_comp, specialize_evalLabels q x m z e, h.evalLabels]
  exact (specialize_evalLabels _ _ _ _ (fun k n => by rw [e k n, F.map_labelOfObj])).symm

variable {J : Type} [Finite J] {v : J → MarkedDG}

lemma memSupport_sub (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (w : ∀ i, SupportedMap (IndexedTensor.choose v).diagram (u i)) (a : DisjointSupports w)
    {i : I} (m : i ∈ q.support) {j : J} (p : j ∈ (w i).support) :
    j ∈ ((IndexedTensor.choose u).substitute w a q).support := by
  rw [IndexedTensor.substitute_support]
  exact mem_iUnion₂_of_mem m p

lemma specialize_sub (q : SupportedMap (IndexedTensor.choose u).diagram Y)
    (w : ∀ i, SupportedMap (IndexedTensor.choose v).diagram (u i)) (a : DisjointSupports w)
    {i : I} (m : i ∈ q.support) {j : J} (p : j ∈ (w i).support)
    (x : ∀ j, (v j).Obj) :
    ((IndexedTensor.choose u).substitute w a q).specialize x (memSupport_sub q w a m p) =
      (w i).specialize x p ≫ q.specialize (fun i => (w i).evalLabels MarkedDG.objectLabels x)
        m := by
  apply constObj_ext x
  intro F z e
  rw [F.map_comp, specialize_evalLabels _ _ _ z e, specialize_evalLabels _ _ _ z e, sub_evalLabels]
  refine (specialize_evalLabels q _ _ _ (fun k n => ?_)).symm
  rw [← evalLabels_constObj]
  apply evalLabels_congr
  intro l m
  exact e l (by rintro rfl; exact Set.disjoint_left.mp (a n) m p)

end

end OAI.CategoryTheory.DG.SupportedMap

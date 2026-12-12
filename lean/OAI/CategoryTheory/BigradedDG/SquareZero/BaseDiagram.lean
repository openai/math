import OAI.CategoryTheory.BigradedDG.SquareZero.HomologyQuotient
import OAI.CategoryTheory.FilteredDG.HomSubcategory

/-!
The weight-zero part of a filtered diagram supplies its base map and marking.
-/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

structure FilteredDiagram (J : Type u) [Category.{v} J] [HasProjections J] (c : GradingBounds) where
  obj : J → FilteredCat c
  map {x y : J} {f : x ⟶ y} (hf : Active f) : obj x ⟶ obj y
  unit {x : J} (h : IsEmpty (Slot x)) : obj x ≅ 𝟙_ (FilteredCat c)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    obj x ⟶ obj a ⊗ obj b

abbrev filteredDiagram (U : SplitDiagram J (FilteredCat c)) : FilteredDiagram J c where
  obj := U.obj
  map := U.map
  unit := U.unit
  split := U.split

structure BaseMap (A : SplitDiagram J DG.DGCat) (U : FilteredDiagram J c) where
  inclusion (x) : A.obj x ⟶ (U.obj x).underlying
  weight (x i j v) : (inclusion x).map i j v ∈ ((U.obj x).filtration _ _).weightSpace 0
  natural {x y : J} {f : x ⟶ y} (hf : Active f) :
    inclusion x ≫ (U.map hf).underlying = A.map hf ≫ inclusion y
  unit {x : J} (h : IsEmpty (Slot x)) :
    inclusion x ≫ (U.unit h).hom.underlying = (A.unit h).hom
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    inclusion x ≫ (U.split d).underlying =
      A.split d ≫ (inclusion a ⊗ₘ inclusion b) ≫ FilteredCat.tensorComparison (U.obj a) (U.obj b)

variable {A : SplitDiagram J DG.DGCat}

namespace BaseMap

variable {U : FilteredDiagram J c} (t : BaseMap A U) {x y a b : J}

abbrev index (i : Label A x) := (t.inclusion x).obj i

abbrev homComplex (i j : Label A x) := totalHom (U.obj x) (t.index i) (t.index j)

abbrev bifiltration (i j : Label A x) := homFiltration (U.obj x) (t.index i) (t.index j)

abbrev homMap (i j : Label A x) : cell A i j ⟶ t.homComplex i j :=
  (t.inclusion x).map i j

def weightZeroMap (i j : Label A x) : cell A i j ⟶ weightSpace (t.bifiltration i j) 0 :=
  DGCat.Subcomplexes.into _ (t.homMap i j) (t.weight x i j)

lemma weightZeroMap_includeWeight (i j : Label A x) :
    t.weightZeroMap i j ≫ includeWeight _ 0 = t.homMap i j :=
  DFunLike.ext _ _ fun _ => rfl

lemma homMap_one (i : Label A x) :
    t.homMap i i (cell_one A i) = (U.obj x).underlying.unit (t.index i) :=
  (t.inclusion x).map_unit i

lemma homMap_mul (i j k : Label A x) (v w) :
    t.homMap i k ((cell_pair A i j k).e v w) =
      ((U.obj x).underlying.comp _ _ _).e (t.homMap j k v) (t.homMap i j w) :=
  (HomTransport.refl (t.inclusion x) i j).pair (.refl ..) (.refl ..) _ _

lemma mapped {f : x ⟶ y} {hf : Active f} {i j}
    (I : Mapped A hf i j) :
    (U.map hf).underlying.obj (t.index i) = t.index j := by
  change (t.inclusion x ≫ (U.map hf).underlying).obj i = _
  rw [t.natural]
  exact congrArg (t.inclusion y).obj I

def action {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    t.homComplex i j ⟶ t.homComplex i' j' :=
  homAt _ (t.mapped I) (t.mapped J')

lemma homTransport_action {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    HomTransport (U.map hf).underlying (t.index i) (t.index j) (t.index i') (t.index j')
      (t.action hf I J') :=
  .hit ..

lemma homMap_action {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    t.homMap i j ≫ t.action hf I J' = cell_map A hf I J' ≫ t.homMap i' j' :=
  ((HomTransport.refl (t.inclusion x) i j).comp (t.homTransport_action hf I J')).same
    ((HomTransport.hit _ I J').comp (.refl ..)) (t.natural hf)

abbrev counit (h : IsEmpty (Slot x)) (i j : Label A x) :
    t.homComplex i j ⟶ 𝟙_ Cochain :=
  (U.unit h).hom.underlying.map _ _

lemma homTransport_counit (h : IsEmpty (Slot x)) (i j : Label A x) :
    HomTransport (U.unit h).hom.underlying (t.index i) (t.index j) ⟨⟩ ⟨⟩ (t.counit h i j) :=
  .refl ..

lemma homMap_counit (h : IsEmpty (Slot x)) (i j : Label A x) :
    t.homMap i j ≫ t.counit h i j = cell_unit A h i j :=
  ((HomTransport.refl (t.inclusion x) i j).comp (t.homTransport_counit h i j)).same
    (HomTransport.refl (A.unit h).hom i j) (t.unit h)

variable {p : x ⟶ a} {q : x ⟶ b}

lemma splitLabels {d : Cuts p q} {i i' i''}
    (I : SplitLabels A d i i' i'') :
    (U.split d).underlying.obj (t.index i) = (t.index i', t.index i'') := by
  change (t.inclusion x ≫ (U.split d).underlying).obj i = _
  rw [t.split]
  exact congrArg (Prod.map (t.inclusion a).obj (t.inclusion b).obj) I

abbrev tensorHom (i j : Label A a) (k l : Label A b) :=
  totalHom (U.obj a ⊗ U.obj b) (t.index i, t.index k) (t.index j, t.index l)

abbrev tensorMap (i j : Label A a) (k l : Label A b) :
    t.homComplex i j ⊗ t.homComplex k l ⟶ t.tensorHom i j k l :=
  pack _ _ _ _ _ _

def splitMap (d : Cuts p q) {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    t.homComplex i j ⟶ t.tensorHom i' j' i'' j'' :=
  homAt _ (t.splitLabels I) (t.splitLabels J')

lemma homTransport_splitMap (d : Cuts p q) {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    HomTransport (U.split d).underlying (t.index i) (t.index j) (t.index i', t.index i'')
      (t.index j', t.index j'')
      (t.splitMap d I J') :=
  .hit ..

lemma homMap_splitMap (d : Cuts p q) {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    t.homMap i j ≫ t.splitMap d I J' =
      cell_split A d I J' ≫ (t.homMap i' j' ⊗ₘ t.homMap i'' j'') ≫ t.tensorMap i' j' i'' j'' :=
  ((HomTransport.refl (t.inclusion x) i j).comp (t.homTransport_splitMap d I J')).same
    ((HomTransport.hit _ I J').comp
      (((HomTransport.refl (t.inclusion a) i' j').tensor (HomTransport.refl
              (t.inclusion b) i'' j'')).comp
        (packHomTransport (U.obj a) (U.obj b) _ _ _ _)))
    (t.split d)

end BaseMap

section
open Category Functor OplaxMonoidal LaxMonoidal

variable {U : SplitDiagram J (FilteredCat c)}
  {F : FilteredCat c ⥤ DG.DGCat} [F.Braided]
  (ι : F ⟶ FilteredCat.total c) [ι.IsMonoidal] [∀ X, Mono (ι.app X)]
  (a : ∀ x, A.obj x ⟶ F.obj (U.obj x))
  (s : ∀ x, A.obj x ⟶ (U.obj x).underlying)
  (eqn : ∀ x, a x ≫ ι.app (U.obj x) = s x)

include eqn

omit [ι.IsMonoidal] in
private lemma natural_iff {x y} {f : x ⟶ y} (hf : Active f) :
    A.map hf ≫ a y = a x ≫ (U.postObj F).map hf ↔
    s x ≫ (U.map hf).underlying = A.map hf ≫ s y := by
  change A.map hf ≫ a y = a x ≫ F.map (U.map hf) ↔
    s x ≫ (FilteredCat.total c).map (U.map hf) = _
  rw [eq_comm, ← cancel_mono (ι.app (U.obj y)), assoc, ι.naturality, ← assoc, eqn, assoc, eqn]

omit [∀ X, Mono (ι.app X)] in
private lemma unit_iff {x} (e : IsEmpty (Slot x)) :
    a x ≫ ((U.postObj F).unit e).hom = (A.unit e).hom ↔
    s x ≫ (U.unit e).hom.underlying = (A.unit e).hom := by
  change a x ≫ F.map (U.unit e).hom ≫ η F = _ ↔
    s x ≫ (FilteredCat.total c).map (U.unit e).hom = _
  have h : ι.app (𝟙_ _) = η F := by
    rw [← cancel_epi (ε F), Monoidal.ε_η, NatTrans.IsMonoidal.unit]
    rfl
  rw [← h, ι.naturality, ← assoc, eqn]

private lemma split_iff {x l r} {p : x ⟶ l} {q : x ⟶ r} (d : Cuts p q) :
    a x ≫ (U.postObj F).split d = A.split d ≫ (a l ⊗ₘ a r) ↔
    s x ≫ (U.split d).underlying = A.split d ≫ (s l ⊗ₘ s r) ≫ FilteredCat.tensorComparison (U.obj l)
      (U.obj r) := by
  change a x ≫ F.map (U.split d) ≫ δ F _ _ = _ ↔
    s x ≫ (FilteredCat.total c).map (U.split d) =
      A.split d ≫ (s l ⊗ₘ s r) ≫ μ (FilteredCat.total c) _ _
  rw [← cancel_mono (μ F (U.obj l) (U.obj r) ≫ ι.app _), assoc, assoc,
    Monoidal.δ_μ_assoc, ι.naturality, ← assoc, eqn,
    assoc, NatTrans.IsMonoidal.tensor, ← assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, eqn, eqn]

end

lemma mono_homIncl (D : HomSubcategory c) (X : FilteredCat c) :
    Mono (D.incl.app X) where
  right_cancellation {B} _ _ h :=
    (D.slice X).ext (fun i => congrArg (fun k : B ⟶ X.underlying => k.obj i) h) h

abbrev baseIn (c : GradingBounds) : FilteredCat.weightZero c ⟶ FilteredCat.total c :=
  (HomSubcategory.weightZero c).incl

abbrev orderZeroPartIn (c : GradingBounds) : FilteredCat.zeroPiece c ⟶ FilteredCat.total c :=
  (HomSubcategory.zeroPiece c).incl

local instance : (baseIn c).IsMonoidal := FilteredCat.weightZero_isMonoidal
local instance : (orderZeroPartIn c).IsMonoidal := FilteredCat.zeroPiece_isMonoidal

local instance (X : FilteredCat c) : Mono ((baseIn c).app X) := mono_homIncl _ _
local instance (X : FilteredCat c) : Mono ((orderZeroPartIn c).app X) := mono_homIncl _ _

/-- Componentwise inclusion to total. -/
abbrev rootAt (U : SplitDiagram J (FilteredCat c)) (x) :
    (U.postObj (FilteredCat.weightZero c)).obj x ⟶ (U.obj x).underlying :=
  (baseIn c).app (U.obj x)

variable {U : SplitDiagram J (FilteredCat c)}

/-- Families into total for base maps. -/
abbrev componentInclusion (a : A ⟶ U.postObj (FilteredCat.weightZero c)) (x) :
    A.obj x ⟶ (U.obj x).underlying :=
  a.app x ≫ rootAt U x

lemma componentInclusion_detect {a b : A ⟶ U.postObj (FilteredCat.weightZero c)}
    (h : ∀ x, componentInclusion a x = componentInclusion b x) : a = b := by
  apply SplitDiagram.Hom.ext
  funext x
  have : Mono (rootAt U x) := mono_homIncl _ _
  rw [← cancel_mono (rootAt U x)]
  exact h x

def baseMap (a : A ⟶ U.postObj (FilteredCat.weightZero c)) : BaseMap A (filteredDiagram U) where
  inclusion := componentInclusion a
  weight x i j v := ((a.app x).map i j v).2
  natural hf :=
    (natural_iff (baseIn c) a.app (componentInclusion a) (fun _ => rfl) hf).mp (a.natural hf)
  unit h :=
    (unit_iff (baseIn c) a.app (componentInclusion a) (fun _ => rfl) h).mp (a.unit h)
  split d :=
    (split_iff (baseIn c) a.app (componentInclusion a) (fun _ => rfl) d).mp (a.split d)

lemma componentInclusion_post {V : SplitDiagram J (FilteredCat c)}
    (a : A ⟶ U.postObj (FilteredCat.weightZero c)) (f : U ⟶ V) (x) :
    componentInclusion (U := V) (a ≫ (SplitDiagram.post J (FilteredCat.weightZero c)).map f) x =
      componentInclusion a x ≫ (f.app x).underlying := by
  change (a.app x ≫ (FilteredCat.weightZero c).map (f.app x)) ≫ (baseIn c).app _ = _
  rw [Category.assoc, (baseIn c).naturality, ← Category.assoc]
  rfl

namespace BaseMap

variable (t : BaseMap A (filteredDiagram U))

def OrderZero : Prop :=
  ∀ x i j v, t.homMap (x := x) i j v ∈ (t.bifiltration i j).F 0

def orderZeroPartLift (e : t.OrderZero) (x) : A.obj x ⟶ (FilteredCat.zeroPiece c).obj (U.obj x) :=
  ((HomSubcategory.zeroPiece c).slice (U.obj x)).lift (t.inclusion x) (t.inclusion x).obj
    (fun _ => rfl)
    (fun i j v => ⟨e x i j v, t.weight x i j v⟩)

lemma orderZeroPartLift_in (e : t.OrderZero) (x) :
    t.orderZeroPartLift e x ≫ (orderZeroPartIn c).app (U.obj x) = t.inclusion x :=
  ((HomSubcategory.zeroPiece c).slice (U.obj x)).lift_inclusion (t.inclusion x) (t.inclusion x).obj
    (fun _ => rfl)
    (fun i j v => ⟨e x i j v, t.weight x i j v⟩)

def orderZeroPart (e : t.OrderZero) : A ⟶ U.postObj (FilteredCat.zeroPiece c) where
  app := t.orderZeroPartLift e
  natural hf :=
    (natural_iff (U := U) (orderZeroPartIn c) _ t.inclusion (t.orderZeroPartLift_in e) hf).mpr (t.natural hf)
  unit h :=
    (unit_iff (U := U) (orderZeroPartIn c) _ t.inclusion (t.orderZeroPartLift_in e) h).mpr (t.unit h)
  split d :=
    (split_iff (U := U) (orderZeroPartIn c) _ t.inclusion (t.orderZeroPartLift_in e) d).mpr (t.split d)

end BaseMap

structure Marking {D : FilteredDiagram J c} (t : BaseMap A D) (s : Extension A) where
  realizeHom (w : Bool) (x i j) : s.component w x i j ⟶ t.homComplex i j
  onBase (x i j) : realizeHom false x i j = s.augmentation x i j ≫ t.homMap i j
  left (w x i j k u v) :
    realizeHom w x i k ((s.left w x i j k).e u v) =
      ((D.obj x).underlying.comp _ _ _).e (t.homMap j k u) (realizeHom w x i j v)
  right (w x i j k u v) :
    realizeHom w x i k ((s.right w x i j k).e u v) =
      ((D.obj x).underlying.comp _ _ _).e (realizeHom w x j k u) (t.homMap i j v)
  action (w) {x y : J} {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    realizeHom w x i j ≫ t.action hf I J' = s.map w hf I J' ≫ realizeHom w y i' j'
  splitMap {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    realizeHom true x i j ≫ t.splitMap d I J' =
      (s.split (.l true) d I J' ≫ (realizeHom true a i' j' ⊗ₘ realizeHom false b i'' j'') ≫
        t.tensorMap i' j' i'' j'') +
      (s.split (.r true) d I J' ≫ (realizeHom false a i' j' ⊗ₘ realizeHom true b i'' j'') ≫
        t.tensorMap i' j' i'' j'')

namespace Marking

open Category
variable {D : FilteredDiagram J c} {t : BaseMap A D} {s : Extension A} (m : Marking t s)

lemma splitMap_nil {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    m.realizeHom false x i j ≫ t.splitMap d I J' =
      s.split .nil d I J' ≫ (m.realizeHom false a i' j' ⊗ₘ m.realizeHom false b i'' j'') ≫
        t.tensorMap i' j' i'' j'' := by
  rw [m.onBase, assoc, t.homMap_splitMap, ← assoc, s.laws.augmentation_split,
    assoc, ← assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, m.onBase, m.onBase]

def pre {r : Extension A} (f : r.Hom s) : Marking t r where
  realizeHom w x i j := f.app w x i j ≫ m.realizeHom w x i j
  onBase := by intros; rw [m.onBase, ← assoc,f.augmentation]
  left := by intros; rw [app_comp,f.left,m.left]; rfl
  right := by intros; rw [app_comp,f.right,m.right]; rfl
  action := by intros; rw [assoc,m.action,← assoc,f.map,assoc]
  splitMap := by
    intros
    rw [assoc, m.splitMap, Preadditive.comp_add]
    congr 1 <;>
      rw [← assoc, f.split, assoc, ← assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]

end Marking

end

end OAI.CategoryTheory.BigradedDG.SquareZero

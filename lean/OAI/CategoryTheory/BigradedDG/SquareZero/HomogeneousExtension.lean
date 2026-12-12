import OAI.CategoryTheory.BigradedDG.SquareZero.BaseDiagram
import OAI.CategoryTheory.BigradedDG.SquareZero.TensorCoherence

/-!
A homogeneous component of a graded diagram determines a square-zero extension of its base.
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

open Category

abbrev componentWeight (n : ℕ) : Bool → Weight
  | false => 0
  | true => (1,n)

lemma SplitsWeight.rate_add {w l r} (d : SplitsWeight w l r) (n) :
    componentWeight n l + componentWeight n r = componentWeight n w := by
  cases w <;> cases l <;> cases r <;> simp [SplitsWeight, componentWeight] at *

variable {A : SplitDiagram J DG.DGCat} {U : SplitDiagram J (FilteredCat c)}

structure RegularGrade (t : BaseMap A (filteredDiagram U)) (n : ℕ) : Prop where
  allow : (1, n) ∈ c.weights
  bij {x} (i j : Label A x) : Function.Bijective (t.weightZeroMap i j)
  concentrated {x} (i j : Label A x) : Concentrated (t.bifiltration i j)

lemma includeWeight_inj {V : Cochain} (P : WeightFiltration V) (u : Weight) :
    Function.Injective (includeWeight P u) :=
  fun _ _ h => Subtype.ext h

namespace RegularGrade

variable {x y z a b : J} {t : BaseMap A (filteredDiagram U)} {n : ℕ} (r : RegularGrade t n)

include r in
lemma componentWeight_mem (w) : componentWeight n w ∈ c.weights := by
  cases w
  · exact c.zero_mem
  · exact r.allow

def iso (i j : Label A x) : cell A i j ≅ weightSpace (t.bifiltration i j) 0 :=
  haveI := (Chains.iso_iff _).mpr (r.bij i j)
  asIso (t.weightZeroMap i j)

def extensionData : ExtensionData A where
  component w _ i j := weightSpace (t.bifiltration i j) (componentWeight n w)
  left w x _ j k := actionL (U.obj x) _ _ _ (t.weightZeroMap j k) (componentWeight n w)
  right w x i j _ := actionR (U.obj x) _ _ _ (t.weightZeroMap i j) (componentWeight n w)
  map w {_ _ _} hf {_ _ _ _} I J' := (t.homTransport_action hf I J').pass.weight (componentWeight n w)
  split {w l p} _ {_ a b _ _} d {_ _ i' j' i'' j''} I J' :=
    (t.homTransport_splitMap d I J').pass.weight (componentWeight n w) ≫
      gradedProjection (U.obj a) (U.obj b)
        (t.index i') (t.index j') (t.index i'') (t.index j'')
        _ (componentWeight n l) (componentWeight n p)
  augmentation _ i j := (r.iso i j).inv

/-- Generator inclusion. -/
def send (w) (i j : Label A x) :
    r.extensionData.component w x i j ⟶ t.homComplex i j :=
  includeWeight _ _

lemma injective (w) (i j : Label A x) :
    Function.Injective (r.send w i j) :=
  includeWeight_inj _ _

lemma augmentation_cancel (i j : Label A x) :
    r.extensionData.augmentation x i j ≫ t.weightZeroMap i j = 𝟙 _ :=
  (r.iso i j).inv_hom_id

lemma onBase (i j : Label A x) :
    r.send false i j = r.extensionData.augmentation x i j ≫ t.homMap i j := by
  rw [← t.weightZeroMap_includeWeight, ← assoc, r.augmentation_cancel]
  exact (Category.id_comp _).symm

lemma left (w) (i j k : Label A x) (u v) :
    r.send w i k ((r.extensionData.left w x i j k).e u v) =
      (mul (U.obj x) _ _ _).e (t.homMap j k u) (r.send w i j v) :=
  actionL_includeWeight (U.obj x) (t.weightZeroMap j k) u v

lemma right (w) (i j k : Label A x) (u v) :
    r.send w i k ((r.extensionData.right w x i j k).e u v) =
      (mul (U.obj x) _ _ _).e (r.send w j k u) (t.homMap i j v) :=
  actionR_includeWeight (U.obj x) (t.weightZeroMap i j) u v

lemma action (w) {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    r.send w i j ≫ t.action hf I J' = r.extensionData.map w hf I J' ≫ r.send w i' j' :=
  (includeWeight_pass (t.homTransport_action hf I J').pass _).symm

lemma homTransport (w) {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    WHomTransport (U.map hf) (componentWeight n w)
      (t.index i) (t.index j) (t.index i') (t.index j') (r.extensionData.map w hf I J') :=
  WHomTransport.of (t.homTransport_action hf I J') _

lemma left_one (w : Bool) (x i j v) : (r.extensionData.left w x i j j).e (cell_one A j) v = v := by
  apply r.injective
  rw [r.left, t.homMap_one]
  exact (U.obj x).underlying.comp_id _

lemma right_one (w : Bool) (x i j v) :
    (r.extensionData.right w x i i j).e v (cell_one A i) = v := by
  apply r.injective
  rw [r.right, t.homMap_one]
  exact (U.obj x).underlying.id_comp _

lemma left_left (w : Bool) (x i j k l a b c) :
    (r.extensionData.left w x i k l).e a ((r.extensionData.left w x i j k).e b c) =
      (r.extensionData.left w x i j l).e ((cell_pair A j k l).e a b) c := by
  apply r.injective
  simp only [r.left, t.homMap_mul]
  exact ((U.obj x).underlying.assoc' _ _ _)

lemma left_right (w : Bool) (x i j k l a b c) :
    (r.extensionData.left w x i k l).e a ((r.extensionData.right w x i j k).e b c) =
      (r.extensionData.right w x i j l).e ((r.extensionData.left w x j k l).e a b) c := by
  apply r.injective
  simp only [r.left, r.right]
  exact ((U.obj x).underlying.assoc' _ _ _)

lemma right_right (w : Bool) (x i j k l a b c) :
    (r.extensionData.right w x i k l).e a ((cell_pair A i j k).e b c) =
      (r.extensionData.right w x i j l).e ((r.extensionData.right w x j k l).e a b) c := by
  apply r.injective
  simp only [r.right, t.homMap_mul]
  exact ((U.obj x).underlying.assoc' _ _ _)

lemma map_left (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (K : Mapped A hf k k') (u v) :
    r.extensionData.map w hf I K ((r.extensionData.left w x i j k).e u v) =
      (r.extensionData.left w y i' j' k').e (cell_map A hf J' K u)
        (r.extensionData.map w hf I J' v) := by
  apply r.injective
  rw [r.left, ← app_comp, ← r.action, app_comp, r.left]
  rw [← app_comp (cell_map _ _ _ _), ← t.homMap_action,
    ← app_comp (r.extensionData.map ..), ← r.action]
  exact (t.homTransport_action hf I J').pair (t.homTransport_action hf J' K)
    (t.homTransport_action hf I K) _ _

lemma map_right (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (K : Mapped A hf k k') (u v) :
    r.extensionData.map w hf I K ((r.extensionData.right w x i j k).e u v) =
      (r.extensionData.right w y i' j' k').e (r.extensionData.map w hf J' K u)
        (cell_map A hf I J' v) := by
  apply r.injective
  rw [r.right, ← app_comp, ← r.action, app_comp, r.right]
  rw [← app_comp (cell_map _ _ _ _), ← t.homMap_action,
    ← app_comp (r.extensionData.map ..), ← r.action]
  exact (t.homTransport_action hf I J').pair (t.homTransport_action hf J' K)
    (t.homTransport_action hf I K) _ _

lemma map_id (w : Bool) (x : J) (i j) :
    r.extensionData.map w (Active.id x) (.id A i) (.id A j) =
      𝟙 (r.extensionData.component w x i j) :=
  (r.homTransport w ..).same (.one ..) (U.map_id x)

lemma map_comp (w : Bool) {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (hf : Active f) (hg : Active g)
    {i j i' j' i'' j''} (I : Mapped A hf i i') (J' : Mapped A hf j j')
    (K : Mapped A hg i' i'') (L : Mapped A hg j' j'') :
    r.extensionData.map w (hf.comp hg) (I.comp K) (J'.comp L) = r.extensionData.map w hf I J' ≫
      r.extensionData.map w hg K L :=
  (r.homTransport w ..).same ((r.homTransport w hf I J').comp (r.homTransport w hg K L))
    (U.map_comp hf hg)

include r in
lemma homMap_inj (i j : Label A x) :
    Function.Injective (t.homMap i j) := by
  rw [← t.weightZeroMap_includeWeight]
  exact (includeWeight_inj _ _).comp (r.bij i j).injective

lemma augmentation_map {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    r.extensionData.augmentation x i j ≫ cell_map A hf I J' =
      r.extensionData.map false hf I J' ≫ r.extensionData.augmentation y i' j' := by
  have : Mono (t.homMap i' j') := (Chains.mono_iff _).mpr (r.homMap_inj _ _)
  rw [← cancel_mono (t.homMap i' j'), assoc, assoc, ← t.homMap_action,
    ← assoc, ← r.onBase, r.action, ← r.onBase]

lemma augmentation_left (x i j k u v) :
    r.extensionData.augmentation x i k ((r.extensionData.left false x i j k).e u v) =
      (cell_pair A i j k).e u (r.extensionData.augmentation x i j v) := by
  apply r.homMap_inj i k
  rw [← app_comp, ← r.onBase, r.left, t.homMap_mul, r.onBase, app_comp]

lemma augmentation_right (x i j k u v) :
    r.extensionData.augmentation x i k ((r.extensionData.right false x i j k).e u v) =
      (cell_pair A i j k).e (r.extensionData.augmentation x j k u) v := by
  apply r.homMap_inj i k
  rw [← app_comp, ← r.onBase, r.right, t.homMap_mul, r.onBase, app_comp]

lemma ideal_zero_empty {x : J} (h : IsEmpty (Slot x)) (i j)
    (v : r.extensionData.component true x i j) :
    v = 0 := by
  have iso : IsIso (t.counit h i j) :=
    HomTransport.iso (f := (FilteredCat.total c).mapIso (U.unit h)) (t.homTransport_counit h i j)
  apply r.injective
  rw [map_zero]
  apply ((Chains.iso_iff _).mp iso).injective
  rw [map_zero]
  let P := homFiltration (𝟙_ (FilteredCat c)) ⟨⟩ ⟨⟩
  let y := t.counit h i j (r.send true i j v)
  have hy : y ∈ P.weightSpace (componentWeight n true) :=
    (t.homTransport_counit h i j).pass.eigenspace (show r.send true i j v ∈ (t.bifiltration i j).weightSpace (componentWeight n true) from v.2)
  exact (P.component_of (small_all _ y)).symm.trans (P.component_complementWeight hy (by
    simp [componentWeight]))

section

variable {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
  {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')

def componentCoproduct (d : Cuts p q) (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')
    (w) :
    r.extensionData.component w x i j ⟶
    gradedHom (U.obj a ⊗ U.obj b)
      (t.index i', t.index i'') (t.index j', t.index j'') (componentWeight n w) :=
  (t.homTransport_splitMap d I J').pass.weight (componentWeight n w)

lemma componentCoproduct_homTransport (w) :
    WHomTransport (U.split d) (componentWeight n w) (t.index i) (t.index j) (t.index i',
        t.index i'')
      (t.index j', t.index j'') (r.componentCoproduct d I J' w) :=
  WHomTransport.of (t.homTransport_splitMap d I J') _

lemma componentCoproduct_includeWeight (w) :
    r.componentCoproduct d I J' w ≫ includeWeight _ _ = r.send w i j ≫ t.splitMap d I J' :=
  includeWeight_pass (t.homTransport_splitMap d I J').pass _

lemma formula {w v v'} (δ : SplitsWeight w v v') :
    r.extensionData.split δ d I J' =
      r.componentCoproduct d I J' w ≫ gradedProjection (U.obj a) (U.obj b)
        (t.index i') (t.index j') (t.index i'') (t.index j'') _ (componentWeight n v)
          (componentWeight n v') := rfl

lemma split_apply {w v v'} (δ : SplitsWeight w v v') (u) :
    r.extensionData.split δ d I J' u = projectTensor (U.obj a) (U.obj b)
      (t.index i') (t.index j') (t.index i'') (t.index j'') (componentWeight n v)
        (componentWeight n v')
      (t.splitMap d I J' (r.send w i j u)) := by
  rw [r.formula, gradedProjection, ← assoc, r.componentCoproduct_includeWeight]
  rfl

end

lemma split_left {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (K : SplitLabels A d k k' k'')
      (u v) :
    r.extensionData.split δ d I K ((r.extensionData.left w x i j k).e u v) =
      (Tensor.pair (r.extensionData.left wa a i' j' k') (r.extensionData.left wb b i'' j'' k'')).e
        (cell_split A d J' K u) (r.extensionData.split δ d I J' v) := by
  rw [r.split_apply, r.left, r.split_apply]
  have p :=
    (t.homTransport_splitMap d I J').pair (t.homTransport_splitMap d J' K)
      (t.homTransport_splitMap d I K)
    (t.homMap j k u) (r.send w i j v)
  erw [p]
  rw [← app_comp (t.homMap j k), t.homMap_splitMap, ← t.weightZeroMap_includeWeight,
      ← t.weightZeroMap_includeWeight,
    app_comp, app_comp]
  have fee : componentWeight n wa + componentWeight n wb ∈ c.weights := by rw [δ.rate_add]; exact r.componentWeight_mem w
  exact projectTensor_left (U.obj a) (U.obj b) fee
    (t.weightZeroMap j' k') (t.weightZeroMap j'' k'')
    (cell_split A d J' K u) _

lemma split_right {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (K : SplitLabels A d k k' k'')
      (u v) :
    r.extensionData.split δ d I K ((r.extensionData.right w x i j k).e u v) =
      (Tensor.pair (r.extensionData.right wa a i' j' k') (r.extensionData.right wb b i'' j'' k'')).e
        (r.extensionData.split δ d J' K u) (cell_split A d I J' v) := by
  rw [r.split_apply, r.right, r.split_apply]
  have p :=
    (t.homTransport_splitMap d I J').pair (t.homTransport_splitMap d J' K)
      (t.homTransport_splitMap d I K)
    (r.send w j k u) (t.homMap i j v)
  erw [p]
  rw [← app_comp (t.homMap i j), t.homMap_splitMap, ← t.weightZeroMap_includeWeight,
      ← t.weightZeroMap_includeWeight,
    app_comp, app_comp]
  have fee : componentWeight n wa + componentWeight n wb ∈ c.weights := by rw [δ.rate_add]; exact r.componentWeight_mem w
  exact projectTensor_right (U.obj a) (U.obj b) fee
    (t.weightZeroMap i' j') (t.weightZeroMap i'' j'')
    _ (cell_split A d I J' v)

lemma homMap_proj (i j : Label A x) :
    t.homMap i j ≫ proj _ 0 ≫ r.extensionData.augmentation x i j = 𝟙 _ := by
  rw [← t.weightZeroMap_includeWeight, assoc, ← assoc (includeWeight ..), includeWeight_proj,
      id_comp]
  exact (r.iso i j).hom_inv_id

private lemma pasteAugmentation {C : Type*}
    [Category C] [MonoidalCategory C]
    {S E L R Z P Q E' L' R' : C}
    (s : E ⟶ L ⊗ R) (w : E' ⟶ L' ⊗ R')
    {h : E' ⟶ E} {l : L' ⟶ L} {r₀ : R' ⟶ R}
    {a : S ⟶ Z} {u : E' ⟶ S} {p : E ⟶ S}
    {x : L ⟶ P} {y : R ⟶ Q}
    {m : P ⊗ Q ⟶ Z} {g : Z ⟶ L' ⊗ R'}
    {d : P ⟶ L'} {e : Q ⟶ R'}
    (pay : p ≫ a = s ≫ (x ⊗ₘ y) ≫ m)
    (null : u = h ≫ p)
    (formula : w = (u ≫ a) ≫ g)
    (cut : m ≫ g = (d ⊗ₘ e))
    (lproj : x ≫ d ≫ l = 𝟙 _)
    (rproj : y ≫ e ≫ r₀ = 𝟙 _) :
    h ≫ s = w ≫ (l ⊗ₘ r₀) := by
  rw [formula, null, assoc h, pay, assoc, assoc, assoc, assoc,
    ← assoc m, cut, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, lproj, rproj]
  simp

lemma augmentation_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    r.extensionData.augmentation x i j ≫ cell_split A d I J' =
      r.extensionData.split .nil d I J' ≫ (r.extensionData.augmentation a i' j' ⊗ₘ
          r.extensionData.augmentation b i'' j'') := by
  refine pasteAugmentation _ _ (t.homMap_splitMap d I J') (r.onBase i j) ?_
    (projectTensor_pack (U.obj a) (U.obj b) _ _ _ _ (v := 0) (w := 0)
      (by simp; exact c.zero_mem))
    (r.homMap_proj i' j') (r.homMap_proj i'' j'')
  rw [r.formula, gradedProjection, ← assoc, r.componentCoproduct_includeWeight]

lemma flip {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    r.extensionData.split δ.flip d.flip I.flip J'.flip = r.extensionData.split δ d I J' ≫
      (β_ _ _).hom := by
  have s := WHomTransport.of (HomTransport.refl (β_ (U.obj a) (U.obj b)).hom.underlying
    (t.index i', t.index i'') (t.index j', t.index j'')) (componentWeight n w)
  rw [r.formula, r.formula,
    (r.componentCoproduct_homTransport ..).same ((r.componentCoproduct_homTransport d I J' w).comp s) (U.flip d),
    assoc]
  erw [gradedProjection_flip (δ.rate_add n) (r.componentWeight_mem w) s]
  exact (assoc ..).symm

private lemma pasteSquare {C : Type*} [Category C]
    {X Y E F G H : C}
    {f : X ⟶ Y} {a : X ⟶ G} {b : Y ⟶ H}
    {g : G ⟶ H}
    {u : X ⟶ E} {v : Y ⟶ F} {w : E ⟶ F}
    {l : E ⟶ G} {m : F ⟶ H}
    (e : f ≫ v = u ≫ w) (n : w ≫ m = l ≫ g)
    (p : a = u ≫ l) (q : b = v ≫ m) :
    f ≫ b = a ≫ g := by rw [q,p,← assoc,e,assoc,n,assoc]

lemma natural {w wa wb} (δ : SplitsWeight w wa wb)
    {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r₀ : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r₀)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r₀)
    {i j k l' m u i' j' k' l'' m' n'}
    (I : SplitLabels A cx i k m) (J' : SplitLabels A cx j l' u)
    (K : SplitLabels A cy i' k' m') (L : SplitLabels A cy j' l'' n')
    (P : Mapped A hf i i') (Q : Mapped A hf j j')
    (D : Mapped A hl k k') (V : Mapped A hl l' l'')
    (W : Mapped A hr m m') (Z : Mapped A hr u n') :
    r.extensionData.map w hf P Q ≫ r.extensionData.split δ cy K L =
      r.extensionData.split δ cx I J' ≫ (r.extensionData.map wa hl D V ⊗ₘ r.extensionData.map wb hr
          W Z) := by
  have tns := WHomTransport.hit (U.map hl ⊗ₘ U.map hr) (componentWeight n w)
    (i := (t.index k, t.index m)) (j := (t.index l', t.index u))
    (i' := (t.index k', t.index m')) (j' := (t.index l'', t.index n'))
    (Prod.ext (t.mapped D) (t.mapped W))
    (Prod.ext (t.mapped V) (t.mapped Z))
  exact pasteSquare
    (((r.homTransport w hf P Q).comp (r.componentCoproduct_homTransport cy K L w)).same
      ((r.componentCoproduct_homTransport cx I J' w).comp tns) (U.natural cx cy hf hl hr el er))
    (gradedProjection_natural (δ.rate_add n) (r.componentWeight_mem w)
      (r.homTransport wa hl D V) (r.homTransport wb hr W Z) tns)
    (r.formula cx I J' δ) (r.formula cy K L δ)

private lemma pasteUnit {C : Type*} [Category C] [MonoidalCategory C]
    {X L H E F : C}
    {a : L ⟶ H} {b : H ⟶ 𝟙_ C} {v : L ⟶ 𝟙_ C}
    {s : X ⟶ L ⊗ X}
    {x : X ⟶ E} {d : E ⟶ F} {z : X ⟶ F}
    {u : E ⟶ L ⊗ X} {w : F ⟶ H ⊗ X}
    (p : x ≫ d = z)
    (q : d ≫ w = u ≫ (a ▷ X))
    (n : z ≫ w ≫ (b ▷ X) = (λ_ X).inv)
    (e : s = x ≫ u)
    (r : v = a ≫ b) :
    s ≫ (v ▷ X) = (λ_ X).inv := by
  rw [← p, assoc, ← assoc d, q] at n
  rw [e, r, comp_whiskerRight, assoc, ← assoc u]
  exact n

lemma cons (w : Bool) {x e : J} {p : x ⟶ e} {q : x ⟶ x} (d : Cuts p q) (eq : q = 𝟙 x)
    (he : IsEmpty (Slot e)) {i j i' j'}
    (I : SplitLabels A d i i' i) (J' : SplitLabels A d j j' j) :
    r.extensionData.split (.r w) d I J' ≫ (r.extensionData.augmentation _ _ _ ≫
        cell_unit A he i' j') ▷ r.extensionData.component w x i j = (λ_ _).inv := by
  have cs := WHomTransport.hit (U.unit he).hom (componentWeight n false)
    (i := t.index i') (j := t.index j') (i' := ⟨⟩) (j' := ⟨⟩) rfl rfl
  have whisk := WHomTransport.hit ((U.unit he).hom ▷ U.obj x) (componentWeight n w)
    (i := (t.index i', t.index i)) (j := (t.index j', t.index j))
    (i' := (⟨⟩, t.index i)) (j' := (⟨⟩, t.index j)) rfl rfl
  have z := WHomTransport.hit (λ_ (U.obj x)).inv (componentWeight n w)
    (i := t.index i) (j := t.index j)
    (i' := (⟨⟩, t.index i)) (j' := (⟨⟩, t.index j)) rfl rfl
  refine pasteUnit (((r.componentCoproduct_homTransport d I J' w).comp whisk).same z
      (U.cons d eq he))
    (gradedProjection_right (zero_add (componentWeight n w)) (r.componentWeight_mem w) cs whisk)
    (gradedProjection_unitor (r.componentWeight_mem w) z)
    (r.formula d I J' (.r w)) ?_
  rw [← t.homMap_counit, ← assoc, ← r.onBase]
  exact (cs.includeWeight_eq (t.homTransport_counit he i' j')).symm

private lemma pasteAssoc {C : Type*} [Category C] [MonoidalCategory C]
    {X L M R E F D G AB BC H K : C}
    {f : X ⟶ E ⊗ R} {g : X ⟶ L ⊗ F} {l : E ⟶ L ⊗ M} {r : F ⟶ M ⊗ R}
    {p : X ⟶ D} {q : X ⟶ G} {s : E ⟶ AB} {t : F ⟶ BC}
    {a : D ⟶ H} {b : G ⟶ K} {c : H ⟶ K}
    {u : D ⟶ E ⊗ R} {v : G ⟶ L ⊗ F}
    {m : H ⟶ AB ⊗ R} {n : K ⟶ L ⊗ BC}
    {k : AB ⟶ L ⊗ M} {j : BC ⟶ M ⊗ R}
    (high : p ≫ a ≫ c = q ≫ b)
    (naturL : a ≫ m = u ≫ (s ▷ R))
    (naturR : b ≫ n = v ≫ (L ◁ t))
    (associator :
      m ≫ (k ▷ R) ≫ (α_ _ _ _).hom =
      c ≫ n ≫ (L ◁ j))
    (ef : f = p ≫ u) (eg : g = q ≫ v) (el : l = s ≫ k) (er : r = t ≫ j) :
    f ≫ (l ▷ R) ≫ (α_ _ _ _).hom =
    g ≫ (L ◁ r) := by
  rw [ef, eg, el, er, comp_whiskerRight, assoc, assoc, ← assoc u,
    ← naturL, assoc, associator, ← assoc a, ← assoc, high, assoc,
    ← assoc b, naturR, MonoidalCategory.whiskerLeft_comp, assoc, assoc]

lemma coassoc {w wa wb wc w₁ w₂} (dd₀ : SplitsWeight w₁ wa wb) (de₀ : SplitsWeight w₂ wb wc)
    (df₀ : SplitsWeight w w₁ wc) (dg₀ : SplitsWeight w wa w₂)
    {x a b c₀ ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r₀ : bc ⟶ b} {t₀ : bc ⟶ c₀}
    {l : x ⟶ a} {h : x ⟶ c₀}
    (d : Cuts p q) (e : Cuts r₀ t₀) (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r₀) (e₃ : j ≫ t₀ = h)
    {X Y D V α β γ δ η κ S T}
    (df : SplitLabels A f X D η) (df' : SplitLabels A f Y V κ)
    (dd : SplitLabels A d D α γ) (dd' : SplitLabels A d V β δ)
    (dg : SplitLabels A g X α S) (dg' : SplitLabels A g Y β T)
    (de : SplitLabels A e S γ η) (de' : SplitLabels A e T δ κ) :
    r.extensionData.split df₀ f df df' ≫ r.extensionData.split dd₀ d dd dd' ▷
      r.extensionData.component wc c₀ η κ ≫
      (α_ _ _ _).hom =
      r.extensionData.split dg₀ g dg dg' ≫ r.extensionData.component wa a α β ◁
        r.extensionData.split de₀ e de de' := by
  have u := WHomTransport.hit (U.split d ▷ U.obj c₀) (componentWeight n w)
    (i := (t.index D, t.index η)) (j := (t.index V, t.index κ))
    (i' := ((t.index α, t.index γ), t.index η)) (j' := ((t.index β, t.index δ), t.index κ))
    (Prod.ext (t.splitLabels dd) rfl) (Prod.ext (t.splitLabels dd') rfl)
  have v := WHomTransport.hit (U.obj a ◁ U.split e) (componentWeight n w)
    (i := (t.index α, t.index S)) (j := (t.index β, t.index T))
    (i' := (t.index α, (t.index γ, t.index η))) (j' := (t.index β, (t.index δ, t.index κ)))
    (Prod.ext rfl (t.splitLabels de)) (Prod.ext rfl (t.splitLabels de'))
  have h₀ := WHomTransport.hit (α_ (U.obj a) (U.obj b) (U.obj c₀)).hom (componentWeight n w)
    (i := ((t.index α, t.index γ), t.index η)) (j := ((t.index β, t.index δ), t.index κ))
    (i' := (t.index α, (t.index γ, t.index η))) (j' := (t.index β, (t.index δ, t.index κ)))
    rfl rfl
  exact pasteAssoc
    (((r.componentCoproduct_homTransport f df df' w).comp (u.comp h₀)).same
      ((r.componentCoproduct_homTransport g dg dg' w).comp v) (U.coassoc d e f g e₁ e₂ e₃))
    (gradedProjection_right (df₀.rate_add n) (r.componentWeight_mem w) (r.componentCoproduct_homTransport d dd dd' w₁) u)
    (gradedProjection_left (dg₀.rate_add n) (r.componentWeight_mem w) (r.componentCoproduct_homTransport e de de' w₂) v)
    (gradedProjection_assoc (dd₀.rate_add n) (de₀.rate_add n)
      (df₀.rate_add n) (dg₀.rate_add n) (r.componentWeight_mem w₁) (r.componentWeight_mem w₂) (r.componentWeight_mem w) h₀)
    (r.formula f df df' df₀) (r.formula g dg dg' dg₀)
    (r.formula d dd dd' dd₀) (r.formula e de de' de₀)

def homogeneousExtension : Extension A :=
  ⟨r.extensionData, {
    left_one := r.left_one
    right_one := r.right_one
    left_left := r.left_left
    left_right := r.left_right
    right_right := r.right_right
    map_left := r.map_left
    map_right := r.map_right
    map_id := r.map_id
    map_comp := r.map_comp
    ideal_zero_empty := r.ideal_zero_empty
    split_left := r.split_left
    split_right := r.split_right
    flip := r.flip
    cons := r.cons
    natural := r.natural
    coassoc := r.coassoc
    augmentation_left := r.augmentation_left
    augmentation_right := r.augmentation_right
    augmentation_map := r.augmentation_map
    augmentation_split := r.augmentation_split }⟩

end RegularGrade

end

end OAI.CategoryTheory.BigradedDG.SquareZero

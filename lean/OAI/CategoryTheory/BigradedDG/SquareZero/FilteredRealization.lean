import OAI.CategoryTheory.BigradedDG.SquareZero.CellRealization
import OAI.CategoryTheory.BigradedDG.SquareZero.HomogeneousExtension

/-!
Compatible realizations of the weight pieces give a filtered realization with its marking.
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
section

variable {M M' N N' P P' : Cochain} {X Y : FilteredCat c}
  {i j k : X.Obj} {r s t : Y.Obj}

def RespectsPair (p : Pairing M N P) (f : M ⟶ totalHom X j k) (g : N ⟶ totalHom X i j)
    (h : P ⟶ totalHom X i k) : Prop :=
  ∀ x y, h (p.e x y) = (mul X i j k).e (f x) (g y)

lemma RespectsPair.box {p : Pairing M N P} {f : M ⟶ totalHom X j k}
    {g : N ⟶ totalHom X i j} {h : P ⟶ totalHom X i k}
    {p' : Pairing M' N' P'} {f' : M' ⟶ totalHom Y s t}
    {g' : N' ⟶ totalHom Y r s} {h' : P' ⟶ totalHom Y r t}
    (L : RespectsPair p f g h) (R : RespectsPair p' f' g' h') :
    RespectsPair (Tensor.pair p p') (box f f') (box g g') (box h h') := by
  have A : PairEquality p (mul X i j k) (𝟙 _) (𝟙 _) h f g (𝟙 _) := L
  have B : PairEquality p' (mul Y r s t) (𝟙 _) (𝟙 _) h' f' g' (𝟙 _) := R
  have e := A.tensor B
  simp only [tensorHom_id, id_whiskerRight] at e
  intro x y
  exact (congrArg (pack X Y i k r t) (e x y)).trans
    (pack_mul X Y i j k r s t ((f ⊗ₘ f') x) ((g ⊗ₘ g') y)).symm

lemma box_weight {v w u} (e : v+w = u)
    {f : M ⟶ totalHom X i j} {g : N ⟶ totalHom Y r s}
    (l : ∀ x, f x ∈ (homFiltration X i j).weightSpace v) (h : ∀ y, g y ∈
        (homFiltration Y r s).weightSpace w) (z) :
    box f g z ∈ (homFiltration (X ⊗ Y) (i, r) (j, s)).weightSpace u := by
  subst u
  induction z using Tensor.induction with
  | _zero => rw [map_zero]; exact Submodule.zero_mem _
  | _add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | _prod x y =>
    exact (packPass ..).eigenspace (WeightFiltration.product_mem_convolution_eigenspace _ _ (l x)
        (h y))

lemma box_bounded {v w u} (e : v+w ≤ u)
    {f : M ⟶ totalHom X i j} {g : N ⟶ totalHom Y r s}
    (l : ∀ x, f x ∈ (homFiltration X i j).F v) (h : ∀ y, g y ∈ (homFiltration Y r s).F w) (z) :
    box f g z ∈ (homFiltration (X ⊗ Y) (i, r) (j, s)).F u := by
  induction z using Tensor.induction with
  | _zero => rw [map_zero]; exact Submodule.zero_mem _
  | _add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | _prod x y =>
    exact (packPass ..).mem (WeightFiltration.product_mem_convolution _ _ e (l x) (h y))

end

abbrev componentOrder (n : ℕ) : Bool → ℕ
  | false => 0
  | true => n

lemma SplitsWeight.componentOrder_add {w l r} (d : SplitsWeight w l r) (n) :
    componentOrder n l + componentOrder n r = componentOrder n w := by
  cases w <;> cases l <;> cases r <;> simp_all [SplitsWeight, componentOrder]

namespace ExtensionFiltration

variable {A : SplitDiagram J DG.DGCat} (b : ExtensionFiltration A)
  {x y z : J}

abbrev underlyingHom (i j : Label A x) := totalHom (b.filteredCategory x) i j

abbrev homDegrees (i j : Label A x) := homFiltration (b.filteredCategory x) i j

abbrev baseHom (i j : Label A x) : cell A i j ⟶ b.underlyingHom i j :=
  b.baseInclusion i j

def summandMap (w) (i j : Label A x) : b.all.component w x i j ⟶ b.underlyingHom i j :=
  match w with
  | false => b.all.augmentation x i j ≫ b.baseInclusion i j
  | true => b.idealInclusion i j

lemma summandMap_false (i j : Label A x) :
    b.summandMap false i j = b.all.augmentation x i j ≫ b.baseHom i j := rfl

lemma summandMap_weight (w) (i j : Label A x) (u) :
    b.summandMap w i j u ∈ (b.homDegrees i j).weightSpace (componentWeight 0 w) := by
  cases w
  · exact b.baseInclusion_weight ..
  · exact b.idealInclusion_weight ..

lemma homTransport_bounded (w) (i j : Label A x) (n) (u) :
    ((b.send n).app w x i j ≫ b.summandMap w i j) u ∈ (b.homDegrees i j).F
      (componentOrder n w) := by
  cases w
  · exact b.baseInclusion_bounded ..
  · exact b.idealInclusion_bounded i j n u

lemma summandMap_left (w) (i j k : Label A x) :
    RespectsPair (b.all.left w x i j k) (b.baseHom j k) (b.summandMap w i j)
      (b.summandMap w i k) := by
  intro u v
  cases w
  · rw [summandMap_false, summandMap_false, app_comp, b.all.laws.augmentation_left]
    exact (b.multiplication_baseInclusion ..).symm
  exact (b.multiplication_left ..).symm

lemma summandMap_right (w) (i j k : Label A x) :
    RespectsPair (b.all.right w x i j k) (b.summandMap w j k) (b.baseHom i j)
      (b.summandMap w i k) := by
  intro u v
  cases w
  · rw [summandMap_false, summandMap_false, app_comp, b.all.laws.augmentation_right]
    exact (b.multiplication_baseInclusion ..).symm
  exact (b.multiplication_right ..).symm

section

variable {p : x ⟶ y} {q : x ⟶ z}

def baseSplit (d : Cuts p q) :
    A.obj x ⟶ (b.filteredCategory y ⊗ b.filteredCategory z).underlying :=
  A.split d ≫ (b.baseFunctor y ⊗ₘ b.baseFunctor z) ≫ FilteredCat.tensorComparison
    (b.filteredCategory y) (b.filteredCategory z)

abbrev tensorComplex (i j : Label A y) (k l : Label A z) :=
  totalHom (b.filteredCategory y ⊗ b.filteredCategory z) (i, k) (j, l)

variable (d : Cuts p q)

abbrev leftIndex (i : Label A x) := ((A.split d).obj i).1

abbrev rightIndex (i : Label A x) := ((A.split d).obj i).2

lemma stereo (i : Label A x) : SplitLabels A d i (leftIndex d i) (rightIndex d i) :=
  rfl

abbrev splitTarget (i j : Label A x) :=
  b.tensorComplex (leftIndex d i) (leftIndex d j) (rightIndex d i) (rightIndex d j)

abbrev bifiltration (i j : Label A x) : WeightFiltration (b.splitTarget d i j) :=
  homFiltration (b.filteredCategory y ⊗ b.filteredCategory z) _ _

def directSumSplit (i j : Label A x) : cell A i j ⟶ b.splitTarget d i j :=
  cell_split A d (stereo d i) (stereo d j) ≫
    box (b.baseHom _ _) (b.baseHom _ _)

lemma directSum_weight (i j : Label A x) (v) :
    b.directSumSplit d i j v ∈ (b.bifiltration d i j).weightSpace 0 := by
  rw [directSumSplit, app_comp]
  apply box_weight (add_zero 0) <;> apply baseInclusion_weight

lemma directSum_bounded (i j : Label A x) (v) :
    b.directSumSplit d i j v ∈ (b.bifiltration d i j).F 0 := by
  rw [directSumSplit, app_comp]
  apply box_bounded (le_of_eq (add_zero 0)) <;> apply baseInclusion_bounded

section

variable {w l r : Bool} (δ : SplitsWeight w l r)

def componentSplit (i j : Label A x) :
    b.all.component w x i j ⟶ b.splitTarget d i j :=
  b.all.split δ d (stereo d i) (stereo d j) ≫
    box (b.summandMap l _ _) (b.summandMap r _ _)

lemma componentSplit_weight (i j : Label A x) (v) :
    b.componentSplit d δ i j v ∈ (b.bifiltration d i j).weightSpace (componentWeight 0 w) := by
  rw [componentSplit, app_comp]
  apply box_weight (δ.rate_add 0) <;> apply summandMap_weight

lemma componentSplit_bounded (i j : Label A x) (n) (v) :
    b.componentSplit d δ i j ((b.send n).app w x i j v) ∈ (b.bifiltration d i j).F
      (componentOrder n w) := by
  rw [componentSplit, ← app_comp, ← assoc, (b.send n).split, assoc, ← box_pre, app_comp]
  apply box_bounded (le_of_eq (δ.componentOrder_add n)) <;> apply homTransport_bounded

lemma componentSplit_left (i j k : Label A x) :
    RespectsPair (b.all.left w x i j k)
      (b.directSumSplit d j k) (b.componentSplit d δ i j) (b.componentSplit d δ i k) := by
  intro u v
  rw [componentSplit, app_comp, b.all.laws.split_left _ _ _ (stereo d j)]
  exact (b.summandMap_left l _ _ _).box (b.summandMap_left r _ _ _) _ _

lemma componentSplit_right (i j k : Label A x) :
    RespectsPair (b.all.right w x i j k)
      (b.componentSplit d δ j k) (b.directSumSplit d i j) (b.componentSplit d δ i k) := by
  intro u v
  rw [componentSplit, app_comp, b.all.laws.split_right _ _ _ (stereo d j)]
  exact (b.summandMap_right l _ _ _).box (b.summandMap_right r _ _ _) _ _

end

def idealSplit (i j : Label A x) : b.ideal i j ⟶ b.splitTarget d i j :=
  b.componentSplit d (.l true) i j + b.componentSplit d (.r true) i j

lemma idealSplit_left (i j k : Label A x) :
    RespectsPair (b.all.left true x i j k)
      (b.directSumSplit d j k) (b.idealSplit d i j) (b.idealSplit d i k) := by
  intro u v
  rw [idealSplit, idealSplit, Chains.add_apply, Chains.add_apply, map_add]
  exact congrArg₂ (· + ·)
    (b.componentSplit_left d (.l true) i j k u v)
    (b.componentSplit_left d (.r true) i j k u v)

lemma idealSplit_right (i j k : Label A x) :
    RespectsPair (b.all.right true x i j k)
      (b.idealSplit d j k) (b.directSumSplit d i j) (b.idealSplit d i k) := by
  intro u v
  rw [idealSplit, idealSplit, Chains.add_apply, Chains.add_apply, map_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·)
    (b.componentSplit_right d (.l true) i j k u v)
    (b.componentSplit_right d (.r true) i j k u v)

def splitting : CellRealization b x (b.filteredCategory y ⊗ b.filteredCategory z) where
  baseInclusion := b.baseSplit d
  idealMap := b.idealSplit d
  weightZero := b.directSum_weight d
  orderZero := b.directSum_bounded d
  weightOne i j v := Submodule.add_mem _
    (b.componentSplit_weight d (.l true) i j v)
    (b.componentSplit_weight d (.r true) i j v)
  bounded i j n v := Submodule.add_mem _
    (b.componentSplit_bounded d (.l true) i j n v)
    (b.componentSplit_bounded d (.r true) i j n v)
  left := b.idealSplit_left d
  right := b.idealSplit_right d

end

def filteredData : FilteredDiagram J twoStepWeight where
  obj := b.filteredCategory
  map hf := (b.action hf).extend
  unit := b.empty
  split d := (b.splitting d).extend

def baseEmbedding : BaseMap A b.filteredData where
  inclusion := b.baseFunctor
  weight _ := b.baseInclusion_weight
  natural hf := (b.action hf).baseFunctor_extend
  unit := b.baseFunctor_empty
  split d := (b.splitting d).baseFunctor_extend

lemma summandMap_action (w) {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    b.summandMap w i j ≫ b.baseEmbedding.action hf I J' =
      b.all.map w hf I J' ≫ b.summandMap w i' j' := by
  cases w
  · change (b.all.augmentation x i j ≫ b.baseEmbedding.homMap i j) ≫ _ =
        _ ≫ b.all.augmentation y i' j' ≫ b.baseEmbedding.homMap i' j'
    rw [assoc, b.baseEmbedding.homMap_action, ← assoc, b.all.laws.augmentation_map, assoc]
  cases I; cases J'
  exact (b.action hf).idealInclusion_extend i j

def marking : Marking b.baseEmbedding b.all where
  realizeHom w _ := b.summandMap w
  onBase _ _ _ := rfl
  left w _ := b.summandMap_left w
  right w _ := b.summandMap_right w
  action w _ _ _ hf := b.summandMap_action w hf
  splitMap := by
    intro x y z p q d i j i' j' i'' j'' I J'
    have a₁ := congrArg Prod.fst I
    have a₂ := congrArg Prod.snd I
    have c₁ := congrArg Prod.fst J'
    have c₂ := congrArg Prod.snd J'
    dsimp only at a₁ a₂ c₁ c₂
    subst i' i'' j' j''
    exact (b.splitting d).idealInclusion_extend i j

lemma jointlySurjective : JointlySurjective b.marking where
  labels _ j := ⟨j, rfl⟩
  segalCondition := by
    intro x Z i j f g h k
    apply DFunLike.ext
    intro v
    rw [b.eq_base_add_ideal v, map_add, map_add]
    exact congrArg₂ (· + ·)
      (Chains.app_eq (b.projectBase i j v) h)
      (Chains.app_eq (b.idealProjection i j v) k)

def diagram : SplitDiagram J (FilteredCat twoStepWeight) := b.jointlySurjective.toDiagram

abbrev baseTransformation : BaseMap A (filteredDiagram b.diagram) := b.baseEmbedding

abbrev baseMarking : Marking b.baseTransformation b.all := b.marking

end ExtensionFiltration

structure FilteredRealization {A : SplitDiagram J DG.DGCat} (b : ExtensionFiltration A) where
  filteredRealization : SplitDiagram J (FilteredCat twoStepWeight)
  baseMap : BaseMap A (filteredDiagram filteredRealization)
  marking : Marking baseMap b.all
  labels (x) : Function.Bijective (baseMap.index (x := x))
  orderZero : baseMap.OrderZero
  homMap_mono (x i j) : Function.Injective (baseMap.homMap (x := x) i j)
  homMap_full (x i j z) (h : z ∈ (baseMap.bifiltration (x := x) i j).weightSpace 0) :
    ∃ v, baseMap.homMap i j v = z
  weightOne (x i j v) : marking.realizeHom true x i j v ∈ (baseMap.bifiltration i j).weightSpace idealWeight
  realizeHom_mono (x i j) : Function.Injective (marking.realizeHom true x i j)
  realizeHom_full (x i j z) (h : z ∈ (baseMap.bifiltration i j).weightSpace idealWeight) :
    ∃ v, marking.realizeHom true x i j v = z
  bifiltration (x i j n v) :
    marking.realizeHom true x i j v ∈ (baseMap.bifiltration i j).F n ↔ ∃ z, b.filterInclusion n i j z = v

namespace ExtensionFiltration
variable {A : SplitDiagram J DG.DGCat} (b : ExtensionFiltration A)

def realization : FilteredRealization b where
  filteredRealization := b.diagram
  baseMap := b.baseTransformation
  marking := b.baseMarking
  labels _ := Function.bijective_id
  orderZero _ _ _ _ := b.baseInclusion_bounded ..
  homMap_mono _ i j _ _ h := congrArg (b.projectBase i j) h
  weightOne _ := b.idealInclusion_weight
  realizeHom_mono _ i j _ _ h := congrArg (b.idealProjection i j) h
  homMap_full _ i j z h := by
    refine ⟨b.projectBase i j z, ?_⟩
    change b.baseInclusion i j _ = _
    apply b.both
    · rfl
    rw [idealProjection_baseInclusion]
    exact (b.idealProjection_skip (by decide : 0 ≠ idealWeight) h).symm
  realizeHom_full _ i j z h := by
    refine ⟨b.idealProjection i j z, ?_⟩
    change b.idealInclusion i j _ = _
    apply b.both
    · rw [projectBase_idealInclusion]
      exact (b.base_skip (by decide : idealWeight ≠ 0) h).symm
    rfl
  bifiltration _ i j n v :=
    b.mem_filtration_iff.trans (b.belongs (n := n) (i := i) (j := j) (z := v))

end ExtensionFiltration

namespace FilteredRealization
variable {A : SplitDiagram J DG.DGCat} {b : ExtensionFiltration A}
  (Y : FilteredRealization b) {x : J}

abbrev filteredMarking (n : ℕ) : Marking Y.baseMap (b.part n) :=
  Y.marking.pre (b.send n)

lemma filteredMarking_onBase (n) (i j : Label A x) :
    (Y.filteredMarking n).realizeHom false x i j =
      (b.part n).augmentation x i j ≫ Y.baseMap.homMap i j :=
  (Y.filteredMarking n).onBase ..

lemma filteredMarking_true (n) (i j : Label A x) :
    (Y.filteredMarking n).realizeHom true x i j =
      b.filterInclusion n i j ≫ Y.marking.realizeHom true x i j := rfl

lemma filteredMarking_bounded (n w) (i j : Label A x) (u) :
    (Y.filteredMarking n).realizeHom w x i j u ∈ (Y.baseMap.bifiltration i j).F
      (componentOrder n w) := by
  cases w
  · rw [filteredMarking_onBase, app_comp]
    exact Y.orderZero ..
  rw [filteredMarking_true, app_comp]
  exact (Y.bifiltration x i j n _).mpr ⟨_, rfl⟩

lemma filteredMarking_weightOne (n) (i j : Label A x) (v) :
    (Y.filteredMarking n).realizeHom true x i j v ∈ (Y.baseMap.bifiltration i j).weightSpace
      idealWeight :=
  Y.weightOne ..

lemma filteredMarking_mono (n) (i j : Label A x) :
    Function.Injective ((Y.filteredMarking n).realizeHom true x i j) :=
  (Y.realizeHom_mono x i j).comp (b.injective n x i j)

lemma filteredMarking_full (n) (i j : Label A x) (z)
    (hw : z ∈ (Y.baseMap.bifiltration i j).weightSpace idealWeight)
    (hf : z ∈ (Y.baseMap.bifiltration i j).F n) :
    ∃ v, (Y.filteredMarking n).realizeHom true x i j v = z := by
  obtain ⟨u, rfl⟩ := Y.realizeHom_full x i j z hw
  obtain ⟨v, rfl⟩ := (Y.bifiltration x i j n u).mp hf
  exact ⟨v, rfl⟩

lemma filteredMarking_up (n) (i j : Label A x) :
    (b.up n).app true x i j ≫ (Y.filteredMarking (n+1)).realizeHom true x i j =
      (Y.filteredMarking n).realizeHom true x i j := by
  change _ ≫ (b.send (n+1)).app true x i j ≫ Y.marking.realizeHom true x i j = _
  rw [← assoc, b.square]
  rfl

lemma filteredMarking_kernel (n) (i j : Label A x) (z) :
    (Y.filteredMarking (n+1)).realizeHom true x i j z ∈ (Y.baseMap.bifiltration i j).F n ↔
      ∃ v, (b.up n).app true x i j v = z := by
  constructor
  · intro h
    obtain ⟨v, e⟩ := Y.filteredMarking_full n i j _ (Y.filteredMarking_weightOne ..) h
    exact ⟨v, Y.filteredMarking_mono _ i j ((Chains.app_eq v (Y.filteredMarking_up n i j)).trans e)⟩
  · rintro ⟨v, rfl⟩
    rw [← app_comp, filteredMarking_up]
    exact Y.filteredMarking_bounded n true i j v

end FilteredRealization

end

end OAI.CategoryTheory.BigradedDG.SquareZero

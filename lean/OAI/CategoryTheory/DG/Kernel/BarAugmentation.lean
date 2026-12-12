import OAI.CategoryTheory.BigradedDG.Morita.ExtendedPairings
import OAI.CategoryTheory.DG.BicategoryData.Extension
import OAI.CategoryTheory.DG.DGModule.Composition
import OAI.CategoryTheory.DG.KernelEquivalence

/-!
The two-sided bar augments to ordinary kernel composition by a quasi-isomorphism when either input
is flat in the corresponding variable.
-/

/-! Comparison of ordinary composition with bar composition. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann

namespace Kernel

variable {A B C D : DG.DGCat} (P : Kernel A B) (Q : Kernel B C)

/-- Ordinary composite of kernels. -/
abbrev compose : Kernel A C := DGModule.compose P Q
local infixr:80 " ⋄ " => compose

abbrev diagonal (A : DG.DGCat) : Kernel A A := TotalKernel.diagonal A

def compositionPairing (a b c) :
    EquivariantPairing (P.bimodule.c a b) (Q.bimodule.c b c) ((P ⋄ Q).bimodule.c a c) where
  op := composePair P Q a b c
  evenLinear_left := evenLinear_composePair_left P Q a b c
  evenLinear_right := evenLinear_composePair_right P Q a b c
  stable t := transform_composePair P Q t a b c

def compositionBalanced : BalancedPairing P.bimodule Q.bimodule (P ⋄ Q).bimodule where
  pairing := compositionPairing P Q
  balance := by
    simp only [compositionPairing]
    point_spine_rw [rightAct_bimodule, leftAct_bimodule, composePair_balance]
  left := by
    simp only [compositionPairing]
    point_spine_rw [leftAct_bimodule, ← column_composePair]
  right := by
    simp only [compositionPairing]
    point_spine_rw [rightAct_bimodule, ← row_composePair]

/-- Canonical augmentation, from derived to ordinary composition. -/
def augment : P.bimodule ⊚ Q.bimodule ⟶ (P ⋄ Q).bimodule :=
  (compositionBalanced P Q).arrow

lemma vanishesOnPositiveBars_augment : VanishesOnPositiveBars (augment P Q) :=
  (compositionBalanced P Q).vanishesOnPositiveBars

lemma mapFiber_augment (a b c)
    (p : BimoduleFiber P.bimodule a b) (q : BimoduleFiber Q.bimodule b c) :
    mapFiber (augment P Q) a c (barPair p q) =
    composePair P Q a b c p q :=
  (compositionBalanced P Q).mapFiber_arrow p q

instance : Epi (augment P Q) where
  left_cancellation {S} f g h := mapFiber_ext fun a c => by
    refine composePair_ext (P := P) (Q := Q) (by point_spine_rw) (by point_spine_rw) ?_
    intro b p q
    have e := congrArg (fun v : P.bimodule ⊚ Q.bimodule ⟶ S => mapFiber v a c (barPair p q)) h
    have aux (v : (P ⋄ Q).bimodule ⟶ S) :=
      (mapFiber_comp (augment P Q) v (barPair p q)).trans
        (congrArg (mapFiber v a c) (mapFiber_augment P Q a b c p q))
    exact (aux f).symm.trans (e.trans (aux g))

variable {P Q} {P' : Kernel A B} {Q' : Kernel B C}

abbrev map (u : P ⟶ P') (v : Q ⟶ Q') :
    P ⋄ Q ⟶ P' ⋄ Q' :=
  DGModule.compose.map u v

lemma send_map (u : P ⟶ P') (v : Q ⟶ Q') (a b c p q) :
    send (Kernel.map u v) (a, c) (composePair P Q a b c p q) =
    composePair P' Q' a b c (send u (a, b) p) (send v (b, c) q) :=
  DGModule.compose.send_map ..

lemma augment_naturality (u : P ⟶ P') (v : Q ⟶ Q') :
    Morita.Bimodule.barMap (bimoduleMap u) (bimoduleMap v) ≫ augment P' Q' =
    augment P Q ≫ bimoduleMap (Kernel.map u v) :=
  ((vanishesOnPositiveBars_augment P' Q').pre _ _).ext ((vanishesOnPositiveBars_augment P Q).comp _)
    (by point_spine_rw [mapFiber_comp, mapFiber_barMap, mapFiber_augment, mapFiber_bimoduleMap, send_map])

/-! ## Compatibility with coherence -/

def diagonalIso (A : DG.DGCat) :
    (Morita.IndexedCategory.ofCategory A).diagonal ≅ (diagonal A).bimodule :=
  bimoduleHomIso _ _ (fun i j => Iso.refl (A.homComplex j i))
    (by
      unfold diagonal
      point_spine_rw [Iso.refl_hom, map_id, leftAct_bimodule, TotalKernel.act_diagonal_column])
    (by
      unfold diagonal
      point_spine_rw [Iso.refl_hom, map_id, rightAct_bimodule, TotalKernel.act_diagonal_row, unop_op])

lemma mapFiber_diagonalIso (A : DG.DGCat) (a b) (x : GrassmannHom A b a) :
    mapFiber (diagonalIso A).hom a b x = x := map_id _

open DGModule.compose (associator leftUnitor rightUnitor
  send_associator send_leftUnitor send_rightUnitor)

lemma augment_leftUnitor (P : Kernel A B) :
    Morita.Bimodule.barMap (diagonalIso A).hom (𝟙 P.bimodule) ≫
      augment (diagonal A) P ≫ bimoduleMap (leftUnitor P).hom =
    P.bimodule.leftAug.asHom :=
  VanishesOnPositiveBars.ext (((vanishesOnPositiveBars_augment ..).comp _).pre _ _)
    (VanishesOnPositiveBars.leftAug _)
    (by
      point_spine_rw_nf [mapFiber_comp, mapFiber_barMap, mapFiber_diagonalIso, mapFiber_id, mapFiber_augment,
        mapFiber_bimoduleMap, send_leftUnitor, mapFiber_leftAug, leftAct_bimodule]
      exact send_leftUnitor P _ _ _ _ _)

lemma augment_rightUnitor (P : Kernel A B) :
    Morita.Bimodule.barMap (𝟙 P.bimodule) (diagonalIso B).hom ≫
      augment P (diagonal B) ≫ bimoduleMap (rightUnitor P).hom =
    P.bimodule.rightAug.asHom :=
  VanishesOnPositiveBars.ext (((vanishesOnPositiveBars_augment ..).comp _).pre _ _)
    (VanishesOnPositiveBars.rightAug _)
    (by
      point_spine_rw_nf [mapFiber_comp, mapFiber_barMap, mapFiber_diagonalIso, mapFiber_id, mapFiber_augment,
        mapFiber_bimoduleMap, mapFiber_rightAug, rightAct_bimodule]
      exact send_rightUnitor P _ _ _ _ _)

lemma augment_associator (P : Kernel A B) (Q : Kernel B C) (R : Kernel C D) :
    (Morita.barAssociatorMap P.bimodule Q.bimodule R.bimodule).asHom ≫
      Morita.Bimodule.barMap (augment P Q) (𝟙 R.bimodule) ≫
      augment (P ⋄ Q) R ≫ bimoduleMap (associator P Q R).hom =
    Morita.Bimodule.barMap (𝟙 P.bimodule) (augment Q R) ≫
      augment P (Q ⋄ R) :=
  VanishesOnPositiveBars.reassociate (vanishesOnPositiveBars_augment P Q)
    ((vanishesOnPositiveBars_augment ..).comp _)
    (vanishesOnPositiveBars_augment Q R) (vanishesOnPositiveBars_augment ..)
    (by
      point_spine_rw_nf [mapFiber_comp, mapFiber_augment, mapFiber_bimoduleMap]
      exact send_associator P Q R _ _ _ _ _ _ _)

end Kernel

/-! ## Factoring discharges through the augmentation -/

namespace Grassmann

variable {I J K' : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K'}
  {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C}

def toBalancedPairing (d : Morita.BalancedPairing P Q R) : BalancedPairing P Q R where
  pairing i j k := {
    op := bi (d.pairing i j k)
    evenLinear_left := evenLinear_bi_left _
    evenLinear_right := evenLinear_bi_right _
    stable t := transform_bi t _ }
  balance := (assoc_iff ..).mpr (d.balance _ _ _ _)
  left := (assoc_iff ..).mpr (d.left _ _ _ _)
  right x y a := ((assoc_iff ..).mpr (fun _ _ _ => (d.right ..).symm) x y a).symm

end Grassmann

namespace Kernel

local infixr:80 " ⋄ " => compose

variable {A B C : DG.DGCat} {P : Kernel A B} {Q : Kernel B C}
  {M : Morita.Bimodule (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B)}
  {N : Morita.Bimodule (Morita.IndexedCategory.ofCategory B) (Morita.IndexedCategory.ofCategory C)}
  {R : Morita.Bimodule (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory C)}
  (u : P.bimodule ⟶ M) (v : Q.bimodule ⟶ N)

def ofBalanced (t : BalancedPairing M N R) :
    DGModule.compose.Pairing P Q R.kernel where
  op i j k x y := (t.pairing i j k).op (mapFiber u i j x) (mapFiber v j k y)
  evenLinear_left _ _ _ _ := (EquivariantPairing.evenLinear_left ..).comp (evenLinear_mapFiber ..)
  evenLinear_right _ _ _ _ := (EquivariantPairing.evenLinear_right ..).comp (evenLinear_mapFiber ..)
  transform_op := by point_spine_rw [EquivariantPairing.stable,transform_mapFiber]
  balance := by
    point_spine_rw [← rightAct_bimodule, ← leftAct_bimodule, mapFiber_rightAct, mapFiber_leftAct, BalancedPairing.balance]
  column := by
    point_spine_rw [← leftAct_bimodule, mapFiber_leftAct, BalancedPairing.left,↓ Morita.Bimodule.kernel_column]
  row := by
    intro k k' z i j x y
    rw [← op_unop (A := C) z]
    point_spine_rw [← rightAct_bimodule, mapFiber_rightAct, BalancedPairing.right,↓ Morita.Bimodule.kernel_row, unop_op]

def factor (d : Morita.BalancedPairing M N R) : (P ⋄ Q).bimodule ⟶ R :=
  bimoduleMap (ofBalanced u v (toBalancedPairing d)).hom ≫ R.uncurrying.inv

lemma mapFiber_factor (d : Morita.BalancedPairing M N R) (i j k x y) :
    mapFiber (factor u v d) i k (composePair P Q i j k x y) =
    bi (d.pairing i j k) (mapFiber u i j x) (mapFiber v j k y) := by
  change send (ofBalanced u v (toBalancedPairing d)).hom (i, k) (composePair P Q i j k x y) = _
  exact (ofBalanced u v (toBalancedPairing d)).send_hom i j k x y

lemma augment_factor (d : Morita.BalancedPairing M N R) :
    augment P Q ≫ factor u v d = Morita.Bimodule.barMap u v ≫ d.barMap.asHom :=
  ((vanishesOnPositiveBars_augment ..).comp _).ext ((VanishesOnPositiveBars.barAugmentation d).pre _
      _)
    (by point_spine_rw [mapFiber_comp,mapFiber_barMap,mapFiber_barAugmentation,
      mapFiber_augment, mapFiber_factor])

end Kernel

end

end OAI.CategoryTheory.DG

/-! Flat kernels and the augmentation. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann

namespace Kernel

variable {A B C D : DG.DGCat}
local infixr:80 " ⋄ " => compose

def FlatFirst (P : Kernel A B) : Prop :=
  ∀ ⦃C : DG.DGCat⦄ ⦃Q Q' : Kernel B C⦄ ⦃v : Q ⟶ Q'⦄, WeakEq v → WeakEq (Kernel.map (𝟙 P) v)

def FlatSecond (Q : Kernel B C) : Prop :=
  ∀ ⦃A : DG.DGCat⦄ ⦃P P' : Kernel A B⦄ ⦃u : P ⟶ P'⦄, WeakEq u → WeakEq (Kernel.map u (𝟙 Q))

structure Flat (P : Kernel A B) : Prop where
  first : FlatFirst P
  second : FlatSecond P

variable {P P' : Kernel A B} {Q Q' : Kernel B C}

namespace Flat

private lemma iso_two_of_six_middle {S : Type*} [Category* S] {x y z w : S}
    (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w)
    (h : IsIso (a ≫ b)) (k : IsIso (b ≫ c)) :
    IsIso b := by
  refine ⟨inv (a ≫ b) ≫ a, ?_, ?_⟩
  · rw [← cancel_mono (b ≫ c)]
    simp only [Category.assoc, Category.id_comp]
    rw [← Category.assoc a b, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, IsIso.inv_hom_id]

private lemma two_of_six_right {x y z w : Morita.Bimodule (Morita.IndexedCategory.ofCategory A)
      (Morita.IndexedCategory.ofCategory C)}
    (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w)
    (h : WeakEq (a ≫ b)) (k : WeakEq (b ≫ c)) :
    WeakEq c := by
  refine (WeakEq.right (f := b) ?_).mp k
  intro i j
  let F :=
    Morita.Bimodule.component (A := Morita.IndexedCategory.ofCategory A)
      (B := Morita.IndexedCategory.ofCategory C) i j ⋙ homologySet
  refine (quasi_iff_map_iso ((Morita.Bimodule.component i j).map b)).mpr ?_
  refine iso_two_of_six_middle (F.map a) (F.map b) (F.map c) ?_ ?_
  · rw [← F.map_comp]
    exact (quasi_iff_map_iso ((Morita.Bimodule.component i j).map _)).mp (h i j)
  · rw [← F.map_comp]
    exact (quasi_iff_map_iso ((Morita.Bimodule.component i j).map _)).mp (k i j)

variable (P Q)

def resolve : Kernel B C :=
  ((Morita.IndexedCategory.ofCategory B).diagonal ⊚ Q.bimodule).kernel

def unwrap : (resolve Q).bimodule ≅ (Morita.IndexedCategory.ofCategory B).diagonal ⊚ Q.bimodule :=
  (Morita.Bimodule.uncurrying _).symm

def lower : resolve Q ⟶ Q :=
  Morita.Bimodule.kernelMap Q.bimodule.leftAug.asHom ≫ (recurry Q).hom

lemma lower_weakEq : WeakEq (lower Q) :=
  WeakEq.comp ((Morita.Bimodule.kernelMap_weakEquiv _).mpr Q.bimodule.leftAug_quasi.weakEquiv)
    (WeakEq.iso _)

lemma unwrap_lower : (unwrap Q).hom ≫ Q.bimodule.leftAug.asHom = bimoduleMap (lower Q) := rfl

def fold : (P ⋄ resolve Q).bimodule ⟶ P.bimodule ⊚ Q.bimodule :=
  factor (𝟙 P.bimodule) (unwrap Q).hom (DerivedBimodule.collapse P.bimodule Q.bimodule)

lemma augment_fold :
    augment P (resolve Q) ≫ fold P Q =
    Morita.Bimodule.barMap (𝟙 P.bimodule) (unwrap Q).hom ≫
      (DerivedBimodule.collapse P.bimodule Q.bimodule).arrow :=
  augment_factor _ _ _

lemma fold_augment :
    fold P Q ≫ augment P Q = bimoduleMap (Kernel.map (𝟙 P) (lower Q)) := by
  let d := (compositionBalanced P Q).barAugmentation
  have h : (DerivedBimodule.collapse P.bimodule Q.bimodule).arrow ≫ augment P Q =
      Morita.Bimodule.barMap (𝟙 P.bimodule) Q.bimodule.leftAug.asHom ≫ augment P Q :=
    (Morita.BalancedPairing.square_iff _ d _ _ _).mp (DerivedBimodule.collapse_to d)
  rw [← cancel_epi (augment P (resolve Q)), ← Category.assoc, augment_fold, Category.assoc, h,
    ← Category.assoc, ← Morita.Bimodule.barMap_comp, Category.id_comp, unwrap_lower]
  exact augment_naturality (𝟙 P) (lower Q)

end Flat

open Flat

lemma FlatFirst.augment_weakEq (h : FlatFirst P) (Q : Kernel B C) :
    WeakEq (augment P Q) := by
  apply two_of_six_right (augment P (resolve Q)) (fold P Q)
  · rw [augment_fold]
    exact WeakEq.comp (Morita.Bimodule.barMap_weakEquiv (WeakEq.id _) (WeakEq.iso _))
      DerivedBimodule.collapse_weakEq
  · rw [fold_augment]
    exact (bimoduleMap_weakEq _).mpr (h (lower_weakEq Q))

lemma map_weakEq_of_augment
    {u : P ⟶ P'} {v : Q ⟶ Q'} (wu : WeakEq u) (wv : WeakEq v)
    (h : WeakEq (augment P Q)) (h' : WeakEq (augment P' Q')) :
    WeakEq (Kernel.map u v) := by
  apply (bimoduleMap_weakEq _).mp
  rw [← WeakEq.right h, ← augment_naturality]
  exact WeakEq.comp (Morita.Bimodule.barMap_weakEquiv ((bimoduleMap_weakEq _).mpr wu)
      ((bimoduleMap_weakEq _).mpr wv)) h'

lemma augment_weakEq_of_map
    {u : P ⟶ P'} {v : Q ⟶ Q'} (wu : WeakEq u) (wv : WeakEq v)
    (h : WeakEq (augment P Q)) (h' : WeakEq (Kernel.map u v)) :
    WeakEq (augment P' Q') := by
  rw [← WeakEq.right (Morita.Bimodule.barMap_weakEquiv ((bimoduleMap_weakEq _).mpr wu)
        ((bimoduleMap_weakEq _).mpr wv)),
    augment_naturality]
  exact WeakEq.comp h ((bimoduleMap_weakEq _).mpr h')

open DGModule.compose (leftUnitor rightUnitor associator)

lemma flat_diagonal (A : DG.DGCat) : Flat (diagonal A) where
  first := by
    intro _ Q Q' v w
    unfold diagonal Kernel.map
    rw [← WeakEq.left (WeakEq.iso (leftUnitor Q').hom),
      DGModule.compose.leftUnitor_naturality]
    exact WeakEq.comp (WeakEq.iso _) w
  second := by
    intro _ P P' u w
    unfold diagonal Kernel.map
    rw [← WeakEq.left (WeakEq.iso (rightUnitor P').hom),
      DGModule.compose.rightUnitor_naturality]
    exact WeakEq.comp (WeakEq.iso _) w

lemma associator_naturality_iff_weakEq {R R' : Kernel C D}
    (u : P ⟶ P') (v : Q ⟶ Q') (w : R ⟶ R') :
    WeakEq (Kernel.map (Kernel.map u v) w) ↔ WeakEq (Kernel.map u (Kernel.map v w)) := by
  unfold Kernel.map
  rw [← WeakEq.left (WeakEq.iso (associator P' Q' R').hom),
    DGModule.compose.associator_naturality, WeakEq.right (WeakEq.iso _)]

lemma FlatFirst.compose (p : FlatFirst P) (q : FlatFirst Q) :
    FlatFirst (P ⋄ Q) := by
  intro _ _ _ _ w
  have e : Kernel.map (𝟙 P) (𝟙 Q) = 𝟙 _ := DGModule.compose.map_id
  rw [← e, associator_naturality_iff_weakEq]
  exact p (q w)

lemma FlatSecond.compose (p : FlatSecond P) (q : FlatSecond Q) :
    FlatSecond (P ⋄ Q) := by
  intro _ _ _ _ w
  have e : Kernel.map (𝟙 P) (𝟙 Q) = 𝟙 _ := DGModule.compose.map_id
  rw [← e, ← associator_naturality_iff_weakEq]
  exact q (p w)

lemma Flat.compose (p : Flat P) (q : Flat Q) :
    Flat (P ⋄ Q) :=
  ⟨p.first.compose q.first, p.second.compose q.second⟩

end Kernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory

open DGModule

variable {A B C : DG.DGCat} {P : Kernel A B} {Q : Kernel B C}

lemma Kernel.flatFirst_of_row (h : ∀ a, ProjectivelyCofibrant (P.row a)) : FlatFirst P := by
  intro C Q Q' v w
  rintro ⟨a, c⟩
  exact balancedTensor.weakEq_left (h a) (g := (columnFunctor _ c).map v) (fun b => w (b, c))

lemma Kernel.flatSecond_of_column (h : ∀ c, ProjectivelyCofibrant (Q.column c)) : FlatSecond Q := by
  intro A P P' u w
  rintro ⟨a, c⟩
  exact balancedTensor.weakEq_right (h c) (f := (rowFunctor a _).map u) (fun b => w (a, b))

lemma DGModule.ProjectivelyCofibrant.flat (h : ProjectivelyCofibrant P) : Kernel.Flat P where
  first := Kernel.flatFirst_of_row h.row
  second := Kernel.flatSecond_of_column h.column

namespace Kernel

lemma flat_resolve (P : Kernel A B) : Flat ((cofibrantReplacement _).obj P) :=
  DGModule.ProjectivelyCofibrant.flat ((free_iff _).mp (cofibrant_replacement P))

lemma FlatSecond.augment_weakEq (h : FlatSecond Q) (P : Kernel A B) :
    WeakEq (Kernel.augment P Q) :=
  augment_weakEq_of_map (weakEq_augment P) (WeakEq.id Q)
    ((flat_resolve P).first.augment_weakEq Q) (h (weakEq_augment P))

end Kernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open BicategoryData

namespace Kernel

open DGModule.compose

/-- Ordinary kernels. -/
abbrev bicategory : BicategoryData DG.DGCat where
  hom := Kernel
  unit := diagonal
  compose := compose
  map := Kernel.map
  map_id _ _ := DGModule.compose.map_id
  map_comp a a' b b' := DGModule.compose.map_comp a b a' b'
  assoc := associator
  left := leftUnitor
  right := rightUnitor
  assoc_naturality := associator_naturality
  left_naturality := leftUnitor_naturality
  right_naturality := rightUnitor_naturality
  pentagon := pentagon
  triangle := triangle

/-- Derive composition via flat resolutions. -/
def resolution : Resolution bicategory where
  Admissible := Flat
  admissible_unit := flat_diagonal
  admissible_compose := Flat.compose
  map_weakEq hx hx' _ _ a b :=
    map_weakEq_of_augment a b (hx.first.augment_weakEq _) (hx'.first.augment_weakEq _)
  R := cofibrantReplacement _
  eps := DG.augment
  admissible_R := flat_resolve
  eps_weakEq := weakEq_augment

end Kernel

namespace MoritaObj

abbrev bimodules (A B : DG.DGCat) :=
  BigradedDG.Morita.Bimodule (BigradedDG.Morita.IndexedCategory.ofCategory A)
    (BigradedDG.Morita.IndexedCategory.ofCategory B)

abbrev bicategory : BicategoryData DGCat :=
  let C := (ofBicategory MoritaObj).reindex MoritaObj.of
  { C with
    hom := fun A B => Ho (bimodules A B)
    cat := fun _ _ => inferInstanceAs (Category (Ho (bimodules _ _))) }

open DerivedHom Coherence

variable {A B C : DG.DGCat} {P P' : bimodules A B} {Q Q' : bimodules B C}

lemma map_ho (a : P ⟶ P') (b : Q ⟶ Q') :
    bicategory.map (ho a) (ho b) = ho (BigradedDG.Morita.Bimodule.barMap a b) := by
  change append (ho a) Q ≫ prepend P' (ho b) = _
  rw [append_ho, prepend_ho, ← ho_comp, ← BigradedDG.Morita.Bimodule.barMap_comp,
    Category.comp_id, Category.id_comp]

lemma map_ho_id (a : P ⟶ P') (Q : bimodules B C) :
    bicategory.map (ho a) (𝟙 (Ho.of Q)) = ho (BigradedDG.Morita.Bimodule.barMap a (𝟙 Q)) := by
  rw [← ho_id, map_ho]

lemma map_id_ho (P : bimodules A B) (b : Q ⟶ Q') :
    bicategory.map (𝟙 (Ho.of P)) (ho b) = ho (BigradedDG.Morita.Bimodule.barMap (𝟙 P) b) := by
  rw [← ho_id, map_ho]

end MoritaObj

namespace Kernel

open MoritaObj.Coherence
open DGModule.compose (leftUnitor rightUnitor associator)

def toBar : LaxFunctor bicategory MoritaObj.bicategory (fun A : DG.DGCat => A) where
  obj P := Ho.of (bimodule P)
  map a := ho (bimoduleMap a)
  map_id P := ho_id _
  map_comp a b := ho_comp (bimoduleMap a) (bimoduleMap b)
  unit A := ho (diagonalIso A).hom
  cmp P Q := ho (Kernel.augment P Q)
  naturality a b := by
    erw [MoritaObj.map_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (augment_naturality a b)
  assoc P Q R := by
    erw [MoritaObj.map_ho_id, MoritaObj.map_id_ho]
    let i := α (bimodule P) (bimodule Q) (bimodule R)
    change _ = i.hom ≫ _
    erw [← cancel_epi i.inv, Iso.inv_hom_id_assoc]
    unfold i
    erw [α_inv, ← ho_comp, ← ho_comp, ← ho_comp, ← ho_comp]
    exact congrArg ho (augment_associator P Q R)
  left P := by
    change _ = (l (bimodule P)).hom
    erw [l_hom, MoritaObj.map_ho_id, ← ho_comp, ← ho_comp]
    exact congrArg ho (augment_leftUnitor P)
  right P := by
    change _ = (r (bimodule P)).hom
    erw [r_hom, MoritaObj.map_id_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (augment_rightUnitor P)

lemma toBar_inverts : toBar.Inverts :=
  fun _ _ _ _ _ w => ((bimoduleMap_weakEq _).mpr w).isIso

lemma toBar_unit_iso (A : DG.DGCat) : IsIso (toBar.unit A) :=
  (WeakEq.iso (diagonalIso A).hom).isIso

def comparison : LaxFunctor resolution.derive MoritaObj.bicategory (fun A : DG.DGCat => A) :=
  resolution.extend toBar toBar_inverts

instance comparison_equivalence (A B : DG.DGCat) :
    (comparison.functor A B).IsEquivalence :=
  inferInstanceAs (derivedEquivalence A B).functor.IsEquivalence

end Kernel

end

end OAI.CategoryTheory.DG

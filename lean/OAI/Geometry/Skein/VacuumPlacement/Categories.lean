import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
Pointed categories for chamber families induce compatible actions on vacuum endomorphism algebras.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped OAI.CategoryTheory.BigradedDG.Morita
open EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

abbrev VacuumData.pointedCategory {R : PhasedCategories} {h : PhaseMode} (X : VacuumData R h) :
    PointedCategory :=
  ⟨X.category, X.vac⟩

variable (R : PhasedCategories) (h : PhaseMode)

abbrev componentData (M : Manifold.Collars.CollaredPiece 2) :=
  (VacuumData.one R h M).pointedCategory

def unaryMap (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    PointedFunctor (componentData R h M) (componentData R h N) :=
  .of _ _ (R.unaryPlacementAction h M N p) (R.emptyBoundaryOps.unary_empty ..)

def binaryMap (M N K : Manifold.Collars.CollaredPiece 2)
    (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    PointedFunctor ((componentData R h M).tensor (componentData R h N)) (componentData R h K) :=
  .of _ _ (R.binaryOp (R.emptyBoundaryOps.binaryOp h M N K p)) (R.emptyBoundaryOps.binary_empty ..)

structure CategoryAction where
  mapPlacement (X Y : VacuumData R h) (p : Placement X.chamberFamily Y.chamberFamily) : PointedFunctor X.pointedCategory Y.pointedCategory
  ident (X) : mapPlacement X X (.id _) = unit _
  seq (X Y Z p q) : mapPlacement X Z (p.seq q) = mapPlacement X Y p ≫ᵥ mapPlacement Y Z q
  pair (X X' Y Y' : VacuumData R h) (p q) :
    mapPlacement (X.pair X') (Y.pair Y') (p.pair q) = (mapPlacement X Y p).tensor (mapPlacement X' Y' q)
  ru (X) : mapPlacement X (X.pair (.none R h)) (.inl _ _) = runit X.pointedCategory
  lu (X) : mapPlacement X ((VacuumData.none R h).pair X) (.inr _ _) = lunit X.pointedCategory
  braid (X Y : VacuumData R h) :
    mapPlacement (X.pair Y) (Y.pair X) (.braid _ _) = braid X.pointedCategory Y.pointedCategory
  assoc (X Y Z : VacuumData R h) :
    mapPlacement ((X.pair Y).pair Z) (X.pair (Y.pair Z)) (.assoc _ _ _) =
      rassociate X.pointedCategory Y.pointedCategory Z.pointedCategory
  transport (X) {Y : ChamberFamily} (p : Placement X.chamberFamily Y) (g : p.Surjective) :
    mapPlacement X (X.transport p g) p = unit _
  surjective (X Y p) : p.Surjective → (mapPlacement X Y p).IsEquivalence
  isotopic (X Y p q) : p.Isotopic q → mapPlacement X Y p = mapPlacement X Y q
  one (M N p) :
    mapPlacement (.one R h M) (.one R h N) (.one _ _ p) = unaryMap R h M N p
  two (M N K p) :
    mapPlacement ((VacuumData.one R h M).pair (.one R h N)) (.one R h K) (.two _ _ _ p) =
      binaryMap R h M N K p

namespace CategoryAction

variable {R h} (D : CategoryAction R h) (X Y : VacuumData R h)

lemma start :
    D.mapPlacement (.none R h) X (.start _) = X.pointedCategory.basepointFunctor :=
  eq_basepointFunctor _

lemma inl :
    D.mapPlacement X (X.pair Y) (.inl _ _) = fst X.pointedCategory Y.pointedCategory := by
  erw [fst_eq, ← D.ru, ← D.ident, ← D.start Y, ← D.pair, ← D.seq]
  rfl

lemma inr :
    D.mapPlacement Y (X.pair Y) (.inr _ _) = snd X.pointedCategory Y.pointedCategory := by
  erw [snd_eq, ← D.lu, ← D.ident, ← D.start X, ← D.pair, ← D.seq]
  rfl

end CategoryAction

namespace Read

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {x y z u : PointedCategory} {A B C D : Morita.DGAlgebra}

def eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) (v : PointedFunctor x y) :
    Morita.AlgebraMorphismClass A B :=
  a.symm ▸ b.symm ▸ v.onBasepointEnd

lemma unit_eval (a : A = x.basepointEnd) : eval a a (unit x) = Morita.AlgebraMorphismClass.id A := by
  cases a
  exact onBasepointEnd_unit _

lemma seq_eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) (c : C = z.basepointEnd)
    (v : PointedFunctor x y) (w : PointedFunctor y z) :
    eval a c (v ≫ᵥ w) = eval a b v ≫ₜ eval b c w := by
  cases a; cases b; cases c
  exact onBasepointEnd_compose ..

lemma iso_eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) {v : PointedFunctor x y}
    (h : v.IsEquivalence) :
    (eval a b v).IsIso :=
  (Morita.AlgebraMorphismClass.isIso_iff _).mpr
    ⟨eval b a h.inv, by rw [← seq_eval, h.compose_inv, unit_eval],
      by rw [← seq_eval, h.inv_compose, unit_eval]⟩

lemma tensor_eq_basepointEnd (a : A = x.basepointEnd) (b : B = y.basepointEnd) : A ▪ B = (x.tensor y).basepointEnd := by
  cases a; cases b; rfl

lemma fst_eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) :
    eval a (tensor_eq_basepointEnd a b) (fst x y) = (Morita.includeLeft A B).algebraClass := by
  cases a; cases b
  exact onBasepointEnd_fst ..

lemma snd_eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) :
    eval b (tensor_eq_basepointEnd a b) (snd x y) = (Morita.includeRight A B).algebraClass := by
  cases a; cases b
  exact onBasepointEnd_snd ..

lemma box_eval (a : A = x.basepointEnd) (b : B = y.basepointEnd) (c : C = z.basepointEnd)
    (d : D = u.basepointEnd)
    (v : PointedFunctor x y) (w : PointedFunctor z u) :
    eval (tensor_eq_basepointEnd a c) (tensor_eq_basepointEnd b d) (v.tensor w) = (eval a b v).tensor (eval c d w) := by
  cases a; cases b; cases c; cases d
  exact onBasepointEnd_tensor ..

def read {R : PhasedCategories} {h : PhaseMode} (X Y : VacuumData R h)
    (v : PointedFunctor X.pointedCategory Y.pointedCategory) :
    Morita.AlgebraMorphismClass X.algebra Y.algebra :=
  eval X.eq Y.eq v

end Read

namespace CategoryAction

variable {R h} (D : CategoryAction R h)

def algebraAction : AlgebraAction R h where
  mapAlgebra X Y p := Read.read X Y (D.mapPlacement X Y p)
  ident X := by rw [D.ident]; exact Read.unit_eval X.eq
  seq X Y Z p q := by rw [D.seq]; exact Read.seq_eval X.eq Y.eq Z.eq _ _
  pair X X' Y Y' p q a b ha hb := by
    rw [D.pair, CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_tensor]
    erw [← ha, ← hb]
    exact Read.box_eval X.eq Y.eq X'.eq Y'.eq _ _
  inl X Y := by rw [D.inl]; exact Read.fst_eval X.eq Y.eq
  inr X Y := by rw [D.inr]; exact Read.snd_eval X.eq Y.eq
  transport X Y p g := by erw [D.transport X p g]; exact Read.unit_eval X.eq
  surjective X Y p g := Read.iso_eval X.eq Y.eq (D.surjective X Y p g)
  isotopic X Y p q g := by rw [D.isotopic X Y p q g]
  one M N p := by
    rw [D.one]
    exact onBasepointEnd_of (X := componentData R h M) (Y := componentData R h N) _
      (R.emptyBoundaryOps.unary_empty ..)
  two M N K p := by
    rw [D.two]
    exact onBasepointEnd_of (X := (componentData R h M).tensor (componentData R h N))
      (Y := componentData R h K) _ (R.emptyBoundaryOps.binary_empty ..)

lemma mapAlgebra_pair (X X' Y Y' : VacuumData R h) (p q) :
    D.algebraAction.mapAlgebra (X.pair X') (Y.pair Y') (p.pair q) =
      (D.algebraAction.mapAlgebra X Y p).tensor (D.algebraAction.mapAlgebra X' Y' q) := by
  unfold algebraAction; dsimp only
  rw [D.pair]
  exact Read.box_eval X.eq Y.eq X'.eq Y'.eq _ _

end CategoryAction

structure FamilyAction where
  familyObject (X : ChamberFamily) : PointedCategory
  mapFamily {X Y} (p : Placement X Y) : PointedFunctor (familyObject X) (familyObject Y)
  cut (X Y) : PointedFunctor (familyObject (X.pair Y)) ((familyObject X).tensor (familyObject Y))
  nil : PointedFunctor (familyObject .none) atObjectUnit
  singleComponent (M) : PointedFunctor (familyObject (.one M)) (componentData R h M)
  isoCut (X Y) : (cut X Y).IsEquivalence
  isoNil : nil.IsEquivalence
  isoSingleComponent (M) : (singleComponent M).IsEquivalence
  surjective {X Y} (p : Placement X Y) : p.Surjective → (mapFamily p).IsEquivalence
  isotopic {X Y} (p q : Placement X Y) : p.Isotopic q → mapFamily p = mapFamily q
  ident (X) : mapFamily (.id X) = unit _
  seq {X Y Z} (p : Placement X Y) (q : Placement Y Z) : mapFamily (p.seq q) = mapFamily p ≫ᵥ mapFamily q
  pair {X X' Y Y'} (p : Placement X Y) (q : Placement X' Y') :
    mapFamily (p.pair q) ≫ᵥ cut Y Y' = cut X X' ≫ᵥ (mapFamily p).tensor (mapFamily q)
  ru (X) :
    mapFamily (.inl X .none) ≫ᵥ cut _ _ ≫ᵥ (unit _).tensor nil = runit _
  lu (X) :
    mapFamily (.inr .none X) ≫ᵥ cut _ _ ≫ᵥ nil.tensor (unit _) = lunit _
  braid (X Y) : mapFamily (.braid X Y) ≫ᵥ cut _ _ = cut _ _ ≫ᵥ braid _ _
  twist (X Y Z) :
    mapFamily (.assoc X Y Z) ≫ᵥ cut _ _ ≫ᵥ (unit _).tensor (cut Y Z) =
      cut _ _ ≫ᵥ (cut X Y).tensor (unit _) ≫ᵥ rassociate _ _ _
  one (M N p) :
    mapFamily (.one M N p) ≫ᵥ singleComponent N =
      singleComponent M ≫ᵥ unaryMap R h M N p
  two (M N K p) :
    mapFamily (.two M N K p) ≫ᵥ singleComponent K =
      cut _ _ ≫ᵥ (singleComponent M).tensor (singleComponent N) ≫ᵥ binaryMap R h M N K p

namespace FamilyAction

variable {R h} (D : FamilyAction R h)

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def descend :
    {X : ChamberFamily} → {S : Morita.BundledCategory} → {x : S} → {A : Morita.DGAlgebra} →
    Presentation R h X S x A → {v : PointedFunctor (D.familyObject X) ⟨S, x⟩ // v.IsEquivalence}
  | _, _, _, _, .none => ⟨D.nil,D.isoNil⟩
  | _, _, _, _, .one M => ⟨D.singleComponent M, D.isoSingleComponent M⟩
  | _, _, _, _, .pair a b =>
    ⟨D.cut _ _ ≫ᵥ (descend a).val.tensor (descend b).val,
      (D.isoCut ..).compose ((descend a).prop.tensor (descend b).prop)⟩
  | _, _, _, _, .transport a p g =>
    ⟨(D.surjective p g).inv ≫ᵥ (descend a).val,
      (D.surjective p g).iso_inv.compose (descend a).prop⟩

def toVacuum (X : VacuumData R h) :
    PointedFunctor (D.familyObject X.chamberFamily) X.pointedCategory :=
  (D.descend X.presentation).val

lemma iso_toVacuum (X : VacuumData R h) : (D.toVacuum X).IsEquivalence :=
  (D.descend X.presentation).prop

lemma toVacuum_none : D.toVacuum (.none R h) = D.nil := rfl

lemma toVacuum_pair (X Y : VacuumData R h) :
    D.toVacuum (X.pair Y) = D.cut _ _ ≫ᵥ (D.toVacuum X).tensor (D.toVacuum Y) := rfl

def induceMap (X Y : VacuumData R h) (p : Placement X.chamberFamily Y.chamberFamily) :
    PointedFunctor X.pointedCategory Y.pointedCategory :=
  (D.iso_toVacuum X).inv ≫ᵥ D.mapFamily p ≫ᵥ D.toVacuum Y

lemma toVacuum_induceMap (X Y : VacuumData R h) (p : Placement X.chamberFamily Y.chamberFamily) :
    D.toVacuum X ≫ᵥ D.induceMap X Y p = D.mapFamily p ≫ᵥ D.toVacuum Y := by
  rw [induceMap, ← assoc, IsEquivalence.compose_inv, unit_compose]

lemma induceMap_eq {X Y : VacuumData R h} {p : Placement X.chamberFamily Y.chamberFamily} {v}
    (e : D.mapFamily p ≫ᵥ D.toVacuum Y = D.toVacuum X ≫ᵥ v) :
    D.induceMap X Y p = v :=
  (D.iso_toVacuum X).morita.precancel ((D.toVacuum_induceMap ..).trans e)

lemma induceMap_twist (X Y Z : VacuumData R h) :
    D.induceMap ((X.pair Y).pair Z) (X.pair (Y.pair Z)) (.assoc _ _ _) =
      rassociate X.pointedCategory Y.pointedCategory Z.pointedCategory := by
  apply D.induceMap_eq
  have e := congrArg (· ≫ᵥ (D.toVacuum X).tensor ((D.toVacuum Y).tensor (D.toVacuum Z)))
    (D.twist X.chamberFamily Y.chamberFamily Z.chamberFamily)
  simp only [assoc, compose_tensor, unit_compose] at e
  erw [← rassociate_nat, ← assoc ((D.cut _ _).tensor _), compose_tensor, unit_compose] at e
  erw [toVacuum_pair, toVacuum_pair, toVacuum_pair, toVacuum_pair, assoc]
  exact e

def categoryAction : CategoryAction R h where
  mapPlacement := D.induceMap
  ident X := D.induceMap_eq (by rw [D.ident, unit_compose, compose_unit])
  seq X Y Z p q := D.induceMap_eq (by
    rw [D.seq, assoc, ← assoc (D.toVacuum X), toVacuum_induceMap, assoc, toVacuum_induceMap])
  pair X X' Y Y' p q := D.induceMap_eq (by
    erw [toVacuum_pair, toVacuum_pair, ← assoc, D.pair, assoc, assoc, compose_tensor,
        compose_tensor,
      toVacuum_induceMap, toVacuum_induceMap])
  ru X := D.induceMap_eq (by
    erw [toVacuum_pair, toVacuum_none, ← runit_nat, ← D.ru, assoc, assoc, compose_tensor,
      unit_compose, compose_unit]
    rfl)
  lu X := D.induceMap_eq (by
    erw [toVacuum_pair, toVacuum_none, ← lunit_nat, ← D.lu, assoc, assoc, compose_tensor,
      unit_compose, compose_unit]
    rfl)
  braid X Y := D.induceMap_eq (by
    erw [toVacuum_pair, toVacuum_pair, ← assoc, D.braid, assoc, assoc, braid_nat])
  assoc := D.induceMap_twist
  transport X Y p g := D.induceMap_eq (by
    change D.mapFamily p ≫ᵥ (D.surjective p g).inv ≫ᵥ D.toVacuum X = D.toVacuum X ≫ᵥ unit _
    rw [← assoc, IsEquivalence.compose_inv, unit_compose, compose_unit])
  surjective X Y p c := (D.iso_toVacuum X).iso_inv.compose ((D.surjective p c).compose (D.iso_toVacuum Y))
  isotopic _ _ p q e := by unfold induceMap; rw [D.isotopic p q e]
  one M N p := D.induceMap_eq (D.one M N p)
  two M N K p := D.induceMap_eq (by
    erw [toVacuum_pair, assoc]; exact D.two M N K p)

end FamilyAction

end

end OAI.Geometry.Skein.VacuumPlacement

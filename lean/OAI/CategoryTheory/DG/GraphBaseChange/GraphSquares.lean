import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.DG.DGCat.Limits

/-!
A commutative square of DG functors gives a comparison between their graph bimodules.
-/

namespace OAI.CategoryTheory.DG.GraphBaseChange

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG
open scoped BigradedDG.Morita

variable {A B C D : DG.DGCat}

abbrev strict (f : A ⟶ B) :
    Morita.DGFunctor (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B) :=
      f

abbrev cograph (f : A ⟶ B) :
    Morita.Bimodule (Morita.IndexedCategory.ofCategory B) (Morita.IndexedCategory.ofCategory A) :=
  (Morita.IndexedCategory.ofCategory B).diagonal.resR f

abbrev graph (f : A ⟶ B) :
    Morita.QuasiFunctor (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B)
      f.obj :=
  Morita.toQuasiFunctor (strict f)

abbrev graphModule (f : A ⟶ B) :
    Morita.Bimodule (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B) :=
  (graph f).bimodule

abbrev restrictedDiag (j : C ⟶ D) (i : B ⟶ D) :
    Morita.Bimodule (Morita.IndexedCategory.ofCategory C) (Morita.IndexedCategory.ofCategory B) :=
  (Morita.IndexedCategory.ofCategory D).diagonal.res j i

variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D} {k : A ⟶ D}

/-- Functoriality with one endpoint aligned. -/
def graphMap (h : s ≫ i = k) : Morita.BimoduleMap (graphModule s) (restrictedDiag k i) :=
  h ▸ ⟨{
    f := fun x a => i.map x (s.obj a)
    right_natural := fun _ _ _ _ _ => i.map_comp ..
    left_natural := fun _ _ _ _ _ => i.map_comp ..
  }⟩

def composeGraphs (h : s ≫ i = k) :
    Morita.BalancedPairing (graphModule s) (graphModule i) (graphModule k) :=
  h ▸ (graphModule i).restrictBalancedPairing (strict s)

lemma composeGraphs_quasi (h : s ≫ i = k) : (composeGraphs h).barMap.QuasiIso := by
  cases h
  exact (graphModule i).restrictMap_quasi (strict s)

lemma composeGraphs_pairing (h : s ≫ i = k) (a x z) (v w) :
    ((composeGraphs h).pairing a x z).e v w =
      ((Morita.IndexedCategory.ofCategory D).compPair z (i.obj x) (k.obj a)).e
        ((graphMap h).app a x v) w := by
  cases h
  rfl

def transportId (D : DG.DGCat) {x y : D.Obj} (e : x = y) :
    (Morita.IndexedCategory.ofCategory D).cohomHom x y :=
  e ▸ (Morita.IndexedCategory.ofCategory D).one x

lemma object_eq (h : s ≫ i = k) (a) : i.obj (s.obj a) = k.obj a :=
  congrArg (fun f => f.obj a) h

def graphCompEquiv (h : s ≫ i = k) :
    Morita.DerivedEquivalence (graphModule s ⊚ graphModule i) (graphModule k) :=
  (composeGraphs h).barMap.toDerivedIso (composeGraphs_quasi h)

lemma graphCompEquiv_h (h : s ≫ i = k) (a) :
    (graphCompEquiv h).cohomMap ((graph s).mark a ⋈ (graph i).mark (s.obj a)) =
      (graph k).mark a ◁ transportId D (object_eq h a) := by
  cases h
  unfold graphCompEquiv
  rw [Morita.BimoduleMap.toDerivedIso_h]
  exact ((graphModule i).restrictMap_barPairing (strict s) a ((graph i).mark (s.obj a))).trans
    (Morita.rightAction_one ((graph (s ≫ i)).mark a)).symm

def commuteGraphs (h : s ≫ i = t ≫ j) :
    Morita.DerivedEquivalence (graphModule s ⊚ graphModule i) (graphModule t ⊚ graphModule j) :=
  (graphCompEquiv h).trans (graphCompEquiv (s := t) (i := j) rfl).symm

private lemma graphCompEquiv_rfl (s : A ⟶ B) (i : B ⟶ D) (a) :
    (graphCompEquiv (s := s) (i := i) rfl).cohomMap ((graph s).mark a ⋈ (graph i).mark (s.obj a)) =
      (graph (s ≫ i)).mark a := by
  rw [graphCompEquiv_h]
  exact Morita.rightAction_one _

lemma commuteGraphs_h (h : s ≫ i = t ≫ j) (a) :
    (commuteGraphs h).cohomMap ((graph s).mark a ⋈ (graph i).mark (s.obj a)) =
      ((graph t).mark a ⋈ (graph j).mark (t.obj a)) ◁ transportId D (object_eq h a) := by
  rw [commuteGraphs, Morita.Zigzag.trans_cohomMap, graphCompEquiv_h]
  apply ((graphCompEquiv (s := t) (i := j) rfl).bijective ..).injective
  rw [Morita.Zigzag.apply_symm, Morita.Zigzag.rightAction, graphCompEquiv_rfl]
  rfl

def square (h : s ≫ i = t ≫ j) :
    Morita.QuasiFunctorSquare (graph s) (graph t) (graph i) (graph j) where
  cell a := transportId D (object_eq h a)
  via := ⟨commuteGraphs h, commuteGraphs_h h⟩

/-- Precompose a discharge in its second argument. -/
def precompRight {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    {C : Morita.IndexedCategory K}
    {P : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C} {R : Morita.Bimodule A C}
    (d : Morita.BalancedPairing P Q' R) (f : Morita.BimoduleMap Q Q') :
      Morita.BalancedPairing P Q R where
  pairing _ _ _ := (d.pairing ..).arg₂ (f.app ..)
  balance a b b' c x g y :=
    (d.balance a b b' c x g (f.app b c y)).trans
      (congrArg ((d.pairing a b' c).e x) (f.underlying.left_natural ..).symm)
  left _ _ _ _ _ _ _ := d.left ..
  right a b c c' x y g :=
    (congrArg ((d.pairing a b c').e x) (f.underlying.right_natural ..)).trans
      (d.right a b c c' x (f.app b c y) g)

/-- Collapse against a right graph on the left. -/
def evalRestriction (t : A ⟶ C) (P : Morita.Bimodule (Morita.IndexedCategory.ofCategory C)
      (Morita.IndexedCategory.ofCategory B)) :
    Morita.BalancedPairing (cograph t) (P.resL t) P where
  pairing y a x := P.pairLeft (t.obj a) y x
  balance _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  left _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  right _ _ _ _ _ _ _ := (P.underlying.assoc' ..).symm

def barBarAugmentation (h : s ≫ i = t ≫ j) :
    Morita.BalancedPairing (cograph t) (graphModule s) (restrictedDiag j i) :=
  precompRight (evalRestriction t (restrictedDiag j i)) (graphMap h)

def barMap (h : s ≫ i = t ≫ j) :
    Morita.BimoduleMap (cograph t ⊚ graphModule s) (restrictedDiag j i) :=
  (barBarAugmentation h).barMap

lemma barBarAugmentation_pairing (h : s ≫ i = t ≫ j) (y a x) (v w) :
    ((barBarAugmentation h).pairing y a x).e v w =
      ((Morita.IndexedCategory.ofCategory D).compPair (i.obj x) (j.obj (t.obj a)) (j.obj y)).e
        (j.map (t.obj a) y v) ((graphMap h).app a x w) := rfl

lemma barMap_app (h : s ≫ i = t ≫ j) (y a x) (v w) :
    (barMap h).app y x (((cograph t).insertPair (graphModule s) y a x).e v w) =
      ((Morita.IndexedCategory.ofCategory D).compPair (i.obj x) (j.obj (t.obj a)) (j.obj y)).e
        (j.map (t.obj a) y v) ((graphMap h).app a x w) :=
  (barBarAugmentation h).barMap_app v w

end

end OAI.CategoryTheory.DG.GraphBaseChange

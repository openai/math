import OAI.CategoryTheory.BigradedDG.Morita.CompositionEquivalence
import OAI.CategoryTheory.BigradedDG.Morita.ExtendedPairings
import OAI.CategoryTheory.DG.DGModule.ExternalTensor

/-!
External tensor products commute with derived bimodule composition by a natural shuffle isomorphism.
-/

/-! External tensor product on the derived category of bimodules. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG DG.DerivedBimodule

variable {I J K L I' J' K' L' : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
variable {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'} {D' : Morita.IndexedCategory L'}

section Sail
variable {f : Morita.DGFunctor A A'} {g : Morita.DGFunctor B B'} {r : Morita.DGFunctor C C'}
  {s : Morita.DGFunctor D D'}
variable {P : Morita.Bimodule A B} {P' : Morita.Bimodule A' B'} {Q : Morita.Bimodule C D}
  {Q' : Morita.Bimodule C' D'}

namespace DG.DerivedBimodule
open MonoidalCategory

abbrev tensorFunctor (f : Morita.DGFunctor A A') (r : Morita.DGFunctor C C') :
    Morita.DGFunctor (A ⊠ C) (A' ⊠ C') :=
  f.tensor r

def BimoduleMapOver.externalTensor (p : BimoduleMapOver f g P P') (q : BimoduleMapOver r s Q Q') :
    BimoduleMapOver (tensorFunctor f r) (tensorFunctor g s) (P.tensor Q) (P'.tensor Q') where
  app i j := Tensor.map (p.app i.1 j.1) (q.app i.2 j.2)
  left a x := DGModule.interchange (f.map _ _) (p.app _ _) (p.app _ _)
    (r.map _ _) (q.app _ _) (q.app _ _) p.left q.left a x
  right x b := DGModule.interchange (p.app _ _) (g.map _ _) (p.app _ _)
    (q.app _ _) (s.map _ _) (q.app _ _) p.right q.right x b

lemma tensorFunctor_id_map (x y : I × K) (a) :
    (tensorFunctor (A := A) (A' := A) (C := C) (C' := C) (.id _) (.id _)).map x y a = a :=
  congrArg (fun m => m a) (Tensor.id (X := A.homComplex x.1 y.1) (Z := C.homComplex x.2 y.2))

end DG.DerivedBimodule
end Sail

variable {P P' P'' : Morita.Bimodule A B} {Q Q' Q'' : Morita.Bimodule C D}

def BigradedDG.Morita.BimoduleMap.tensor (p : Morita.BimoduleMap P P')
    (q : Morita.BimoduleMap Q Q') :
    Morita.BimoduleMap (P.tensor Q) (P'.tensor Q') where
  underlying := {
    f j i := Tensor.map (p.app i.1 j.1) (q.app i.2 j.2)
    right_natural := by
      intros _ _ _ x b
      have e := ((BimoduleMapOver.pure p).externalTensor (BimoduleMapOver.pure q)).right x b
      erw [tensorFunctor_id_map] at e
      exact e
    left_natural := by
      intros _ _ _ a x
      have e := ((BimoduleMapOver.pure p).externalTensor (BimoduleMapOver.pure q)).left a x
      erw [tensorFunctor_id_map] at e
      exact e
  }

lemma DG.DerivedBimodule.on_outer {X Y Z W : Cochain} (f : Hom X Y) (g : Hom Z W) (x y) :
    Morita.CohomologyMap.ofMap (Tensor.map f g) (Morita.crossProduct x y) =
      Morita.crossProduct (Morita.CohomologyMap.ofMap f x) (Morita.CohomologyMap.ofMap g y) := by
  obtain ⟨a, _, rfl⟩ := X.surj x
  obtain ⟨b, _, rfl⟩ := Z.surj y
  change mapH _ _ = Morita.crossProduct (mapH f _) (mapH g _)
  rw [Morita.crossProduct, Pairing.H_cl, mapH_cl, mapH_cl, mapH_cl, Morita.crossProduct,
      Pairing.H_cl]
  exact Cochain.cl_congr _ (Tensor.map_prod f g a b)

namespace BigradedDG.Morita.Bimodule

/-- External tensor product element. -/
def pairH {i j k l} (x : P.cohomology i j) (y : Q.cohomology k l) :
    (P.tensor Q).cohomology (i, k) (j, l) := crossProduct x y

variable (A B C D)

def tensorFunctor :
    Morita.Bimodule A B × Morita.Bimodule C D ⥤ Morita.Bimodule (A ⊠ C) (B ⊠ D) where
  obj X := X.1.tensor X.2
  map f := BimoduleMap.tensor f.1 f.2
  map_id X := app_ext fun i j x =>
    congrArg (fun m => m x) (Tensor.id (X := X.1.c i.1 j.1) (Z := X.2.c i.2 j.2))
  map_comp f g := app_ext fun i j x =>
    congrArg (fun m => m x)
      (Tensor.comp (BimoduleMap.app f.1 i.1 j.1) (BimoduleMap.app f.2 i.2 j.2)
        (BimoduleMap.app g.1 _ _) (BimoduleMap.app g.2 _ _)).symm

variable {A B C D}

lemma tensorFunctor_derives : Homotopical (Bimodule.tensorFunctor A B C D) :=
  fun _ _ _ h i j => Tensor.quasi _ _ (h.1 i.1 j.1) (h.2 i.2 j.2)

end BigradedDG.Morita.Bimodule

lemma BigradedDG.Morita.BimoduleMap.tensor_pairH {i j k l} (p : Morita.BimoduleMap P P')
    (q : Morita.BimoduleMap Q Q') (x : P.cohomology i j) (y : Q.cohomology k l) :
    (p.tensor q).mapCohomology (Morita.Bimodule.pairH x y) = Morita.Bimodule.pairH
      (p.mapCohomology x) (q.mapCohomology y) :=
  on_outer (p.app i j) (q.app k l) x y

namespace DG.DerivedHom

def externalTensor (p : DerivedHom P P') (q : DerivedHom Q Q') :
    DerivedHom (P.tensor Q) (P'.tensor Q') :=
  Morita.Bimodule.tensorFunctor_derives.hoAction (pair p q)

lemma externalTensor_ho (p : P ⟶ P') (q : Q ⟶ Q') :
    externalTensor (ho p) (ho q) = ho (Morita.BimoduleMap.tensor p q).asHom := by
  rw [externalTensor, pair_ho]
  exact Morita.Bimodule.tensorFunctor_derives.map_ho _

lemma externalTensor_id (P : Morita.Bimodule A B) (Q : Morita.Bimodule C D) :
    externalTensor (𝟙 (Ho.of P)) (𝟙 (Ho.of Q)) = 𝟙 _ := by
  rw [externalTensor, pair_id, HoAction.id]
  rfl

@[reassoc]
lemma externalTensor_comp (p : DerivedHom P P') (p' : DerivedHom P' P'') (q : DerivedHom Q Q')
    (q' : DerivedHom Q' Q'') :
    externalTensor (p ≫ p') (q ≫ q') = externalTensor p q ≫ externalTensor p' q' := by
  unfold externalTensor
  rw [pair_comp, HoAction.comp]

instance (p : DerivedHom P P') (q : DerivedHom Q Q') [IsIso p] [IsIso q] :
    IsIso (externalTensor p q) := by
  unfold externalTensor
  infer_instance

private lemma externalTensor_outer_ho {i j k l} (p : P ⟶ P') (q : Q ⟶ Q')
    (x : P.cohomology i j) (y : Q.cohomology k l) :
    fiberH (externalTensor (ho p) (ho q)) (Morita.Bimodule.pairH x y) =
      Morita.Bimodule.pairH (fiberH (ho p) x) (fiberH (ho q) y) := by
  rw [externalTensor_ho, fiberH_ho, fiberH_ho, fiberH_ho]
  exact Morita.BimoduleMap.tensor_pairH ..

lemma externalTensor_outer {i j k l} (p : DerivedHom P P') (q : DerivedHom Q Q')
    (x : P.cohomology i j) (y : Q.cohomology k l) :
    fiberH (externalTensor p q) (Morita.Bimodule.pairH x y) = Morita.Bimodule.pairH (fiberH p x)
      (fiberH q y) := by
  induction p, q using DerivedHom.induct₂ with
  | arr => exact externalTensor_outer_ho ..
  | rev hp hq =>
    apply (fiberH_bijective (externalTensor hp.isoHo.hom hq.isoHo.hom) _ _).injective
    rw [← fiberH_comp, ← externalTensor_comp, hp.isoHo.inv_hom_id, hq.isoHo.inv_hom_id,
        externalTensor_id, fiberH_id]
    rw [WeakEq.isoHo_hom, WeakEq.isoHo_hom, externalTensor_outer_ho,
      ← fiberH_comp, ← fiberH_comp, ← hp.isoHo_hom, ← hq.isoHo_hom,
      hp.isoHo.inv_hom_id, hq.isoHo.inv_hom_id, fiberH_id, fiberH_id]
  | comp _ _ _ _ ih ih' =>
    rw [externalTensor_comp, fiberH_comp, ih, ih', fiberH_comp, fiberH_comp]

end DG.DerivedHom

end

end OAI.CategoryTheory

/-! There is a derived natural isomorphism. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG DG.DerivedBimodule

open BigradedDG.Morita.Bimodule

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {P P₁ P₂ : Morita.Bimodule A B} {Q Q₁ Q₂ : Morita.Bimodule B C}
  {U U₁ : Morita.Bimodule A C}

namespace DG.DerivedHom

def horiz (p : DerivedHom P P₁) (q : DerivedHom Q Q₁) : DerivedHom (P ⊚ Q) (P₁ ⊚ Q₁) :=
  append p Q ≫ prepend P₁ q

instance (p : DerivedHom P P₁) (q : DerivedHom Q Q₁) [IsIso p] [IsIso q] :
    IsIso (horiz p q) := by unfold horiz; infer_instance

lemma horiz_barPair (p : DerivedHom P P₁) (q : DerivedHom Q Q₁) {i j k}
    (x : P.cohomology i j) (y : Q.cohomology j k) :
    fiberH (horiz p q) (x ⋈ y) = fiberH p x ⋈ fiberH q y := by
  rw [horiz, fiberH_comp, append_barPair, prepend_barPair]

end DG.DerivedHom
open DG.DerivedHom

variable {I' J' K' : Type} {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'}
variable {P' P₁' : Morita.Bimodule A' B'} {Q' Q₁' : Morita.Bimodule B' C'}
  {U' U₁' : Morita.Bimodule A' C'}

namespace DG.DerivedHom
open MoritaObj.Coherence

variable (P P' Q Q')

abbrev lowerQ (P : Morita.Bimodule A B) (P' : Morita.Bimodule A' B') (Q : Morita.Bimodule B C)
    (Q' : Morita.Bimodule B' C') :
    DerivedHom ((P.tensor P') ⊚ ((B.diagonal ⊚ Q).tensor (B'.diagonal ⊚ Q')))
    (P.tensor P' ⊚ Q.tensor Q') :=
  horiz (𝟙 _) (externalTensor (l Q).hom (l Q').hom)

def shuffle (P : Morita.Bimodule A B) (P' : Morita.Bimodule A' B') (Q : Morita.Bimodule B C)
    (Q' : Morita.Bimodule B' C') :
    DerivedHom (P.tensor P' ⊚ Q.tensor Q') ((P ⊚ Q).tensor (P' ⊚ Q')) :=
  inv (lowerQ (P := P) (Q := Q) (P' := P') (Q' := Q')) ≫
    ((collapse P Q).tensor (collapse P' Q')).derived

instance : IsIso (shuffle P P' Q Q') := by
  have w : WeakEq ((collapse P Q).tensor (collapse P' Q')).arrow :=
    Morita.BalancedPairing.tensor_quasi _ _ collapse_weakEq collapse_weakEq
  have : IsIso ((collapse P Q).tensor (collapse P' Q')).derived := w.isIso
  unfold shuffle
  infer_instance

@[reassoc]
lemma lower_shuffle :
    lowerQ P P' Q Q' ≫ shuffle P P' Q Q' =
      ((collapse P Q).tensor (collapse P' Q')).derived := by
  rw [shuffle, IsIso.hom_inv_id_assoc]

end DG.DerivedHom

namespace BigradedDG.Morita.BalancedPairing

lemma derived_barPairing (d : BalancedPairing P Q U) {i j k} (x : P.cohomology i j)
    (y : Q.cohomology j k) :
    fiberH d.derived (x ⋈ y) = (d.pairing i j k).H.e x y := by
  rw [derived, fiberH_ho]
  exact d.barPairing x y

lemma tensor_derived_barPairing (d : BalancedPairing P Q U) (d' : BalancedPairing P' Q' U')
    {i j k i' j' k'} (x : P.cohomology i j) {x' : P'.cohomology i' j'} (g : Homogeneous 0 x')
    (y : Q.cohomology j k) (y' : Q'.cohomology j' k') :
    fiberH (d.tensor d').derived (pairH x x' ⋈ pairH y y') =
      pairH (fiberH d.derived (x ⋈ y)) (fiberH d'.derived (x' ⋈ y')) := by
  rw [derived_barPairing, derived_barPairing, derived_barPairing]
  exact crossProduct_pair_of_degree_zero (d.pairing i j k) (d'.pairing i' j' k') x g y y'

end BigradedDG.Morita.BalancedPairing

namespace DG.DerivedHom
open MoritaObj.Coherence

attribute [local irreducible] comp Morita.Bimodule.tensor
attribute [local irreducible] shuffle horiz externalTensor

lemma collapse_barPair {i j k} (x : P.cohomology i j) (y : (B.diagonal ⊚ Q).cohomology j k) :
    fiberH (collapse P Q).derived (x ⋈ y) = x ⋈ (fiberH (l Q).hom y) := by
  rw [collapse_derived, prepend_barPair, l_hom]

lemma shuffle_barPair_outer {i j k i' j' k'} (x : P.cohomology i j) {x' : P'.cohomology i' j'}
    (g : Morita.Homogeneous 0 x')
    (y : Q.cohomology j k) (y' : Q'.cohomology j' k') :
    fiberH (shuffle P P' Q Q') (pairH x x' ⋈ pairH y y') =
      pairH (x ⋈ y) (x' ⋈ y') := by
  obtain ⟨z, rfl⟩ := (fiberH_bijective (l Q).hom _ _).surjective y
  obtain ⟨z', rfl⟩ := (fiberH_bijective (l Q').hom _ _).surjective y'
  have e := congrArg (fun m => fiberH m (pairH x x' ⋈ pairH z z'))
    (lower_shuffle (P := P) (P' := P') (Q := Q) (Q' := Q'))
  rw [fiberH_comp, lowerQ, horiz_barPair, fiberH_id, externalTensor_outer,
    Morita.BalancedPairing.tensor_derived_barPairing _ _ _ g,
    collapse_barPair, collapse_barPair] at e
  exact e

end DG.DerivedHom

end

end OAI.CategoryTheory

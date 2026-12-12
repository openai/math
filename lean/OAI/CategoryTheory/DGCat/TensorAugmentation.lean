import OAI.CategoryTheory.DGCat.TensorInterchange

/-!
The comparison for an external tensor product respects bar augmentations.
-/

namespace OAI.CategoryTheory.DGCat.ExternalTensor.CoendPairing

open OAI.Algebra.BigradedComplex BigradedDG
open BigradedDG.StrictCoend BigradedDG.StrictCoend.Construction
  BigradedDG.StrictCoend.BimoduleComposition BigradedDG.StrictCoend.Functoriality
  BigradedDG.StrictCoend.FlatResolution
open LinearMap
noncomputable section

open DGCat
open Interchange
variable {A B : DGCategory}
variable (L : LeftModule A.toSemicategory) {R R' : RightModule A.toSemicategory}
variable (P : LeftModule B.toSemicategory) {Q Q' : RightModule B.toSemicategory}

abbrev precomp {X : Cochain} (s : R'.Morphism R) (x : CoendPair (R.barData L) X) :
    CoendPair (R'.barData L) X where
 p i := (x.p i).arg₁ (s.hom i)
 is_balanced := @fun a b z f k => by rw [Pairing.e_arg₁,s.naturality, x.is_balanced]; rfl

lemma augment_precomp {X : Cochain} (s : R'.Morphism R) (x : CoendPair (R.barData L) X) :
    (precomp L s x).augment = x.augment.comp (s.barMap L).onBar := by

 have t :
     (universal (R'.barData L)).desc (precomp L s x) = ((universal (R.barData L)).desc x).comp
       (mapFst L s) := by
   apply (universal (R'.barData L)).ext_hom
   intro i z k; rw [(universal _).desc_pair, CochainMap.comp_apply, mapFst_pair, (universal _).desc_pair]; rfl
 rw [augment_eq_desc (precomp L s x), t, augment_eq_desc x]
 change ((universal (R.barData L)).desc x).comp ((mapFst L s).comp (onto (R'.barData L)).augment) =
   _
 rw [change_l]; rfl

lemma quasi_precomp_iff {X : Cochain} (s : R'.Morphism R) (h : s.ObjectwiseQuasi)
    (x : CoendPair (R.barData L) X) :
    (precomp L s x).augment.QuasiIso ↔ x.augment.QuasiIso := by
 rw [augment_precomp]
 exact ⟨fun v => cancel_l v (s.quasi h L), fun v => CochainMap.quasiIso_comp _ _ (s.quasi h L) v⟩

abbrev rightBimoduleMap (f : R'.Morphism R) : (rightBimodule R').Map (rightBimodule R) where
 f a _ := f.hom a
 right_natural := fun i j b => f.naturality i j
 left_natural := by
   intro i a b z k
   change f.hom i _ = _
   change f.hom i (0 : R'.C i) = (0 : R.C i); simp

abbrev rightTensorMap (r : R'.Morphism R) (q : Q'.Morphism Q) :=
  (Interchange.map (rightBimoduleMap r) (rightBimoduleMap q)).asRight ((), ())

lemma rightTensorMap_apply (r : R'.Morphism R) (q : Q'.Morphism Q) i z k :
    (rightTensorMap r q).hom i ((product _ _).e z k) = (product _ _).e (r.hom i.1 z)
      (q.hom i.2 k) := Tensor.map_prod ..

private lemma pair_ext {X Y Z : Cochain} (p q : Pairing X Y Z) (h : ∀ x y, p.e x y = q.e x y) :
    p = q := by
  cases p; cases q; congr; exact LinearMap.ext₂ h

private lemma coendPair_ext {W : BarData} {X : Cochain} {x y : CoendPair W X}
    (h : ∀ i a b, (x.p i).e a b = (y.p i).e a b) :
    x = y := by
  cases x; cases y; congr; exact funext fun i => pair_ext _ _ (h i)

lemma precomp_tensorPair {X Y : Cochain} (s : R'.Morphism R) (t : Q'.Morphism Q)
    (x : CoendPair (R.barData L) X)
    (y : CoendPair (Q.barData P) Y) :
    precomp (leftTensor L P) (rightTensorMap s t) (tensorPair L R P Q x y) =
    tensorPair L R' P Q' (precomp L s x) (precomp P t y) := by
 apply coendPair_ext
 intro i r p
 induction r using Tensor.ind with
 | ha => simp only [map_add,LinearMap.add_apply, *]
 | hp z w a b h k =>
   induction p using Tensor.ind with
   | ha => simp only [map_add, *]
   | hp n l c d hk hl =>
     change _ = (Tensor.pair ( (x.p i.1).arg₁ (s.hom i.1)) ( (y.p i.2).arg₁ (t.hom i.2))).e _ _
     change (Tensor.pair (x.p i.1) (y.p i.2)).e ((rightTensorMap s t).hom i _) _ = _
     rw [rightTensorMap_apply]; erw [Tensor.pair_eq (x.p i.1) (y.p i.2) ((t.hom _).preservesDegree k) hk]; erw [Tensor.pair_eq ((x.p i.1).arg₁ (s.hom i.1)) ((y.p i.2).arg₁ (t.hom i.2)) k hk]; rfl

lemma quasi_tensorPair {X Y : Cochain} (x : CoendPair (R.barData L) X)
    (y : CoendPair (Q.barData P) Y)
   (a : L.Unital A.units) (b : R.Unital A.units) (c : P.Unital B.units) (d : Q.Unital B.units)
   (u : x.augment.QuasiIso) (v : y.augment.QuasiIso) :
     (tensorPair L R P Q x y).augment.QuasiIso := by
 let S := resolve R A.units b
 let T := resolve Q B.units d
 let w := rightTensorMap S.ε T.ε
 have W : w.ObjectwiseQuasi := fun i => Tensor.quasi _ _ (S.quasi i.1) (T.quasi i.2)
 apply (quasi_precomp_iff (leftTensor L P) _ W (tensorPair L R P Q x y)).mp
 rw [show w = rightTensorMap S.ε T.ε from rfl, precomp_tensorPair]
 exact quasi_tensorPair_of_flat L S.resolved P T.resolved _ _ a S.unital c T.unital S.flat T.flat
    ((quasi_precomp_iff L S.ε S.quasi x).mpr u) ((quasi_precomp_iff P T.ε T.quasi y).mpr v)

end

end OAI.CategoryTheory.DGCat.ExternalTensor.CoendPairing

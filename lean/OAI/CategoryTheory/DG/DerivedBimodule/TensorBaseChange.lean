import OAI.CategoryTheory.BigradedDG.Morita.PointedInterchange
import OAI.CategoryTheory.DG.DerivedBimodule.DerivedSquares
import OAI.CategoryTheory.DG.TensorCocones

/-!
External tensor products of DG algebra squares preserve derived base change.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open MonoidalCategory

section Pay

variable {I J K I' J' K' : Type}
  {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {C : Morita.IndexedCategory K}
    {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
    {C' : Morita.IndexedCategory K'}
  {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {U : Morita.Bimodule A C}
  {P' : Morita.Bimodule A' B'} {Q' : Morita.Bimodule B' C'} {U' : Morita.Bimodule A' C'}

private lemma weakEq_of_square {X Y Z W : Cochain}
    (a : X ⟶ Y) (b : X ⟶ Z) (c : Y ⟶ W) (d : Z ⟶ W)
    (e : ∀ x, c.map (a.map x) = d.map (b.map x))
    (wb : WeakEq b) (wc : WeakEq c) (wd : WeakEq d) : WeakEq a := by
  have h : a ≫ c = b ≫ d := CochainMap.eq_of_apply_eq e
  rw [← wc.left, h]
  exact wb.comp wd

lemma pairing_quasi {f : Morita.DGFunctor A A'} {g : Morita.DGFunctor B B'}
    {h : Morita.DGFunctor C C'}
    (d : Morita.BalancedPairing P Q U) (d' : Morita.BalancedPairing P' Q' U')
    (p : BimoduleMapOver f g P P') (q : BimoduleMapOver g h Q Q') (u : BimoduleMapOver f h U U')
    (hp : ∀ i j k x y,
      u.app i k ((d.pairing i j k).e x y) =
        (d'.pairing _ _ _).e (p.app i j x) (q.app j k y))
    (w : (p.horiz q).Quasi)
    (v : u.Quasi)
    (t : d'.barMap.QuasiIso) :
    d.barMap.QuasiIso := by
  intro i k
  exact weakEq_of_square (d.barMap.app i k) ((p.horiz q).app i k) (u.app i k)
    (d'.barMap.app (f.obj i) (h.obj k)) (pairing_square d d' p q u hp i k)
    (w i k) (v i k) (t _ _)

end Pay

section

variable {X Y Z X' Y' Z' T T' : Cochain}
variable (p : Pairing X Y Z) (p' : Pairing X' Y' Z')

lemma pair_arg₁ (f : Hom T X) (f' : Hom T' X') (x y) :
    (Tensor.pair p p').e (Tensor.map f f' x) y =
      (Tensor.pair (p.arg₁ f) (p'.arg₁ f')).e x y := by
  have h := DGModule.interchange (p := p.arg₁ f) (q := p'.arg₁ f') (p' := p) (q' := p')
    f Y.id Z.id f' Y'.id Z'.id (fun _ _ => rfl) (fun _ _ => rfl) x y
  rw [Tensor.id, Tensor.id] at h
  exact h.symm

lemma pair_arg₂ (g : Hom T Y) (g' : Hom T' Y') (x y) :
    (Tensor.pair p p').e x (Tensor.map g g' y) =
      (Tensor.pair (p.arg₂ g) (p'.arg₂ g')).e x y := by
  have h := DGModule.interchange (p := p.arg₂ g) (q := p'.arg₂ g') (p' := p) (q' := p')
    X.id g Z.id X'.id g' Z'.id (fun _ _ => rfl) (fun _ _ => rfl) x y
  rw [Tensor.id, Tensor.id] at h
  exact h.symm

end

variable {A B C D A' B' C' D' : Morita.DGAlgebra}
open BigradedDG.Morita.DGAlgebra (chainMap)

def tensorCograph (f : A ⟶ B) (f' : A' ⟶ B') :
    BimoduleMapOver (prodInclusion B B') (prodInclusion A A') (cograph (f ⊗ₘ f'))
      ((cograph f).tensor (cograph f')) where
  app _ _ := (B ⊗ B').complex.id
  left _ _ := rfl
  right x y := pair_arg₂ (mu B) (mu B') (chainMap f) (chainMap f') x y

def tensorGraphModule (f : A ⟶ B) (f' : A' ⟶ B') :
    BimoduleMapOver (prodInclusion A A') (prodInclusion B B') (graphModule (f ⊗ₘ f'))
      ((graphModule f).tensor (graphModule f')) where
  app _ _ := (B ⊗ B').complex.id
  left x y := pair_arg₁ (mu B) (mu B') (chainMap f) (chainMap f') x y
  right _ _ := rfl

def tensorRestrictedDiag (f : A ⟶ C) (f' : A' ⟶ C') (g : B ⟶ C) (g' : B' ⟶ C') :
    BimoduleMapOver (prodInclusion A A') (prodInclusion B B') (restrictedDiag (f ⊗ₘ f') (g ⊗ₘ g'))
      ((restrictedDiag f g).tensor (restrictedDiag f' g')) where
  app _ _ := (C ⊗ C').complex.id
  left x y := pair_arg₁ (mu C) (mu C') (chainMap f) (chainMap f') x y
  right x y := pair_arg₂ (mu C) (mu C') (chainMap g) (chainMap g') x y

variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}
variable {s' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {t' : C' ⟶ D'}

attribute [local irreducible] Morita.BalancedPairing.barMap

lemma tensor_comm (k : s ≫ i = g ≫ t) (k' : s' ≫ i' = g' ≫ t') :
    (s ⊗ₘ s') ≫ (i ⊗ₘ i') = (g ⊗ₘ g') ≫ (t ⊗ₘ t') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, k, k']

lemma quasi_bar_tensor {k : s ≫ i = g ≫ t} {k' : s' ≫ i' = g' ≫ t'}
    (w : (barMap k).QuasiIso) (w' : (barMap k').QuasiIso) :
    (barMap (tensor_comm k k')).QuasiIso := by
  refine pairing_quasi (barAugmentation (tensor_comm k k'))
    ((barAugmentation k).tensor (barAugmentation k'))
    (tensorCograph g g') (tensorGraphModule s s') (tensorRestrictedDiag t t' i i') ?_ ?_ ?_ ?_
  · intro _ _ _ x y
    exact (pair_arg₁ (mu D) (mu D') (chainMap t) (chainMap t') x
      (Tensor.map (chainMap i) (chainMap i') y)).trans
        (pair_arg₂ _ _ (chainMap i) (chainMap i') x y)
  · refine BimoduleMapOver.Quasi.horiz ?_ ?_ ?_ ?_
    · exact fun _ _ => CochainMap.quasiIso_id (C ⊗ C').complex.cx
    · exact fun _ _ => CochainMap.quasiIso_id (B ⊗ B').complex.cx
    · exact ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
    · exact fun _ _ => CochainMap.quasiIso_id (A ⊗ A').complex.cx
  · exact fun _ _ => CochainMap.quasiIso_id (D ⊗ D').complex.cx
  · exact Morita.BalancedPairing.tensor_quasi _ _ w w'

lemma TwoSidedBaseChange.tensor {k : s ≫ i = g ≫ t} {k' : s' ≫ i' = g' ≫ t'}
    (w : TwoSidedBaseChange k) (w' : TwoSidedBaseChange k') :
    TwoSidedBaseChange (tensor_comm k k') :=
  ⟨quasi_bar_tensor w.1 w'.1, quasi_bar_tensor w.2 w'.2⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

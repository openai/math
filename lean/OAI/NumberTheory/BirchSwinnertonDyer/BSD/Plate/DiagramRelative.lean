module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair

/-!
# Products on pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']
variable {X Y X' Y' Z Z' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}

namespace Dia

open ProdCat

/-- Singleton diagonal. -/
abbrev diagonal (X : C) : of X ⟶ᵈ (of X).tensor (of X) :=
  ofHom (diag X) ≫ᵈ (ofProd X X).inv

lemma diagonal_row (X : C) (i) :
    (diagonal X).mat i = Word.single ⟨((),()), diag X⟩ := by
  simp [diagonal, DMat.seq_apply, ofProd, tensorOf_inv, mat_ofHom]
  erw [Category.comp_id]
  rfl

/-- Product of a pair with a singleton. -/
def pairTensor (u : X ⟶ Y) (Z : C) :
    ((pair u).tensor (of Z)).Iso (pair (pm u (𝟙 Z))) :=
  ((pair u).tensorOf Z).trans (mapPairIso u (right Z))

lemma pairTensor_hom_inl (u : X ⟶ Y) (Z : C) :
    (pairTensor u Z).hom.mat (.inl (),()) =
      Word.single ⟨.inl (), 𝟙 (X ×ᶜ Z)⟩ := by
  simp [pairTensor, DMat.seq_apply, tensorOf_hom, mapPairIso, Hom.mapConeIso_hom_inl]
  rfl

lemma pairTensor_hom_inr (u : X ⟶ Y) (Z : C) :
    (pairTensor u Z).hom.mat (.inr (),()) =
      Word.single ⟨.inr (), 𝟙 (Y ×ᶜ Z)⟩ := by
  simp [pairTensor, DMat.seq_apply, tensorOf_hom, mapPairIso, Hom.mapConeIso_hom_inr]
  rfl

lemma pairTensor_inv_inl (u : X ⟶ Y) (Z : C) :
    (pairTensor u Z).inv.mat (.inl ()) =
      Word.single ⟨(.inl (),()), 𝟙 (X ×ᶜ Z)⟩ := by
  simp [pairTensor, DMat.seq_apply, tensorOf_inv, mapPairIso]
  erw [Hom.mapConeIso_inv_inl]
  rfl

lemma pairTensor_inv_inr (u : X ⟶ Y) (Z : C) :
    (pairTensor u Z).inv.mat (.inr ()) =
      Word.single ⟨(.inr (),()), 𝟙 (Y ×ᶜ Z)⟩ := by
  simp [pairTensor, DMat.seq_apply, tensorOf_inv, mapPairIso]
  erw [Hom.mapConeIso_inv_inr]
  rfl

lemma pairTensor_natural (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') (z : Z ⟶ Z') :
    (pairMap x y sq).tensor (ofHom z) ≫ᵈ (pairTensor u' Z').hom =
      (pairTensor u Z).hom ≫ᵈ pairMap (pm x z) (pm y z) (by simp [sq]) := by
  apply Hom.ext
  funext i
  rcases i with ⟨(⟨⟨⟩⟩|⟨⟨⟩⟩),⟨⟩⟩
  <;> simp [DMat.seq_apply, DMat.tensor_apply₀, mat_ofHom,
    pairMap_left, pairMap_right, pairTensor_hom_inl, pairTensor_hom_inr]
  <;> erw [Category.comp_id, Category.id_comp]

/-- Relative diagonal into the product of the pair with its ambient. -/
def pairDiag (u : X ⟶ Y) : pair u ⟶ᵈ (pair u).tensor (of Y) :=
  pairMap (fork (𝟙 X) u) (diag Y) (u' := pm u (𝟙 Y))
    (by apply ProdCat.ext <;> simp) ≫ᵈ (pairTensor u Y).inv

lemma pairDiag_inl (u : X ⟶ Y) :
    (pairDiag u).mat (.inl ()) =
      Word.single ⟨(.inl (),()), fork (𝟙 X) u⟩ := by
  simp [pairDiag, DMat.seq_apply, pairMap_left, pairTensor_inv_inl]
  erw [Category.comp_id]

lemma pairDiag_inr (u : X ⟶ Y) :
    (pairDiag u).mat (.inr ()) =
      Word.single ⟨(.inr (),()), diag Y⟩ := by
  simp [pairDiag, DMat.seq_apply, pairMap_right, pairTensor_inv_inr]
  erw [Category.comp_id]

lemma pairDiag_natural (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') :
    pairMap x y sq ≫ᵈ pairDiag u' =
      pairDiag u ≫ᵈ (pairMap x y sq).tensor (ofHom y) := by
  apply Hom.ext
  funext i
  rcases i with (⟨⟨⟩⟩|⟨⟨⟩⟩)
  <;> simp [DMat.seq_apply, DMat.tensor_apply₀, mat_ofHom,
    pairMap_left, pairMap_right, pairDiag_inl, pairDiag_inr]
  · erw [comp_fork, Category.comp_id, Category.id_comp, sq]
  · have e : y ≫ diag Y' = diag Y ≫ pm y y := by apply ProdCat.ext <;> simp
    erw [e]

lemma pairDiag_pr₁ (u : X ⟶ Y) :
    pairDiag u ≫ᵈ pr₁ (pair u) Y = (pair u).id := by
  apply Hom.ext
  funext i
  rcases i with (⟨⟨⟩⟩|⟨⟨⟩⟩)
  <;> simp [DMat.seq_apply, pairDiag_inl, pairDiag_inr, pr₁_row]
  · erw [fork_fst]
    rfl
  · erw [diag_fst]

lemma map_pairDiag (u : X ⟶ Y) (F : C ⥤ C') :
    (pairDiag u).map F ≫ᵈ (pair u).tensorCmp (of Y) F ≫ᵈ
      (mapPairIso u F).hom.tensorRight (of (F.obj Y)) =
      (mapPairIso u F).hom ≫ᵈ pairDiag (F.map u) := by
  apply Hom.ext
  funext i
  rcases i with (⟨⟨⟩⟩|⟨⟨⟩⟩)
  <;> simp [DMat.seq_apply, pairDiag_inl, pairDiag_inr, mat_tensorCmp, DMat.cmp,
    DMat.map_apply, DMat.tensor_id_right, mapPairIso, Hom.mapConeIso_hom_inl,
    Hom.mapConeIso_hom_inr]
  · erw [pairDiag_inl, Category.comp_id, cmp_fork, F.map_id]
    rfl
  · erw [pairDiag_inr, Category.comp_id, diag, cmp_fork, F.map_id]
    rfl

end Dia

namespace Theory.Pair

variable {T T' U U' V V' W : Theory C}
  {R : Type} [CommRing R]
  (p : T.Pair U V)
variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

open Dia ProdCat

/-- Relative product with an absolute right factor. -/
@[instance_reducible] def rel (u : X ⟶ Y) :
    DG.Pair (T.pull u).Fiber (U.obj Y) (V.pull u).Fiber :=
  (p.eval (pair u) (of Y)).post ((pairDiag u).eval V)

lemma rel_apply (u : X ⟶ Y) (a b) :
    p.rel u a b = (p.app Y a.1 b, p.app X a.2 (U.pull u b)) := by
  change (pairDiag u).eval V (p.eval (pair u) (of Y) a b) = _
  refine eval_ext fun i => ?_
  rcases i with (⟨⟨⟩⟩|⟨⟨⟩⟩)
  <;> simp [Dia.Hom.get_eval, pairDiag_inl, pairDiag_inr, get_eval]
  · erw [pull_fork_outer, Theory.pull_id]
    rfl
  · exact p.pull_diag_outer Y a.1 b

lemma rel_pre (F : C' ⥤ C) {X Y : C'} (u : X ⟶ Y) :
    (p.pre F).rel u = p.rel (F.map u) := by
  apply DG.Pair.ext
  intro a b
  rw [rel_apply]
  exact (p.rel_apply ..).symm

lemma ev_pairDiag (u : X ⟶ Y) (a b) :
    (pairDiag u).ev V (p.ev (pair u) (of Y) a b) = (p.rel u).H a b :=
  (DG.Pair.H_post_eq (p.rel u) (p.eval (pair u) (of Y)) ((pairDiag u).eval V)
    (fun _ _ => rfl) a b).symm

@[instance_reducible] def relOuter (u : X ⟶ Y) (Z : C) :
    DG.Pair (T.pull u).Fiber (U.obj Z) (V.pull (pm u (𝟙 Z))).Fiber :=
  (p.eval (pair u) (of Z)).post ((pairTensor u Z).inv.eval V)

lemma relOuter_apply (u : X ⟶ Y) (Z : C) (a b) :
    p.relOuter u Z a b = (p.outer Y Z a.1 b, p.outer X Z a.2 b) := by
  change (pairTensor u Z).inv.eval V (p.eval (pair u) (of Z) a b) = _
  refine eval_ext fun i => ?_
  rcases i with (⟨⟨⟩⟩|⟨⟨⟩⟩)
  <;> simp [Dia.Hom.get_eval, pairTensor_inv_inl, pairTensor_inv_inr, get_eval]
  <;> erw [Theory.pull_id]
  <;> rfl

lemma ev_pairTensor (u : X ⟶ Y) (Z : C) (a b) :
    (pairTensor u Z).inv.ev V (p.ev (pair u) (of Z) a b) = (p.relOuter u Z).H a b :=
  (DG.Pair.H_post_eq (p.relOuter u Z) (p.eval (pair u) (of Z)) ((pairTensor u Z).inv.eval V)
    (fun _ _ => rfl) a b).symm

end Theory.Pair
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

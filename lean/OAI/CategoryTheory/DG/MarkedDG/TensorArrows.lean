import OAI.CategoryTheory.BigradedDG.Morita.RowRealization
import OAI.CategoryTheory.DG.CohomologyTensor

/-!
External products of representing bimodules define the tensor of two marked arrows and respect
composition.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {g : I → J}

lemma comparison_reify (F : Morita.QuasiFunctor A B g) (r : F.bimodule.Realization) :
    Comparison (F.markedMap ≫ strict r.targetInclusion) (strict r.sourceInclusion)
      (fun i => ofIso (r.iso i)) := by
  refine comparison_post F r.targetInclusion (Morita.toQuasiFunctor r.sourceInclusion)
    r.comparison.toDerivedMap r.iso ?_
  intro i
  rw [Morita.Zigzag.toDerivedMap_cohomMap]
  change r.mapCohomology (F.mark i) = r.target.underlying.one _ ⋄ (r.iso i).val
  rw [Morita.id_cohomComp, r.iso_val]

lemma qff_marked (F : Morita.QuasiFunctor A B g) :
    QuasiFullyFaithful F.markedMap ↔ F.FullyFaithful := Iff.rfl

private lemma qff_reify (F : Morita.QuasiFunctor A B g) (r : F.bimodule.Realization) :
    QuasiFullyFaithful (strict r.targetInclusion) :=
      (qff_marked (Morita.toQuasiFunctor r.targetInclusion)).mpr r.fullyFaithful

variable {X Y : MarkedDG}

lemma straighten (a : X ⟶ Y) :
    ∃ (D : DG.DGCat) (u : X.dgCat ⟶ D) (v : Y.dgCat ⟶ D) (p : X.Obj → ArrowUnit D.marked.dg),
      DKEquivalence (strict v) ∧ Comparison (a ≫ strict v) (strict u) p := by
  induction a using induction with | named f F =>
  let r := F.bimodule.realize
  refine ⟨r.target.underlying.toCategory, r.sourceInclusion, r.targetInclusion, _,
      ⟨qff_reify F r, ?_⟩, comparison_reify F r⟩
  change ∀ y : X.Obj ⊕ Y.Obj, ∃ x, ∃ p : ArrowUnit r.target.underlying,
    RepresentsIso y (r.targetInclusion.obj x) p
  rintro (i|j)
  · exact ⟨f i, _, representsIso_ofIso (r.iso i).symm⟩
  · exact ⟨j, 1, representsIso_one.mpr rfl⟩

end MarkedDG

end

end OAI.CategoryTheory.DG

/-! Binary tensor of named arrows. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}

namespace MarkedDG
open ArrowMonoid ArrowUnit

variable {f f' : I → K} {g g' : J → L}

lemma ComparesArrows.box {F : Morita.QuasiFunctor A C f} {G : Morita.QuasiFunctor B D g}
    {F' : Morita.QuasiFunctor A C f'} {G' : Morita.QuasiFunctor B D g'}
    {a : I → ArrowUnit C} {b : J → ArrowUnit D}
    (h : ComparesArrows F F' a) (k : ComparesArrows G G' b) :
    ComparesArrows (F.tensor G) (F'.tensor G')
      (fun ij => tensorCode (f ij.1) (g ij.2) (a ij.1) (b ij.2)) := by
  obtain ⟨p, hp, ⟨z⟩⟩ := h
  obtain ⟨q, hq, ⟨w⟩⟩ := k
  refine ⟨fun ij => (p ij.1).tensor (q ij.2), ?_, ⟨⟨z.eqv.tensor w.eqv, ?_⟩⟩⟩
  · intro i; beta_reduce; rw [← hp, ← hq, tensorCode_ofIso]
  · rintro ⟨i, j⟩
    dsimp only [Morita.QuasiFunctor.tensor, Prod.map]
    rw [Morita.Zigzag.tensor_cohomMap, z.app, w.app]
    exact (Morita.Kunneth.shuffle_zero (F'.bimodule.pairRight ..) (G'.bimodule.pairRight ..)
      (F'.mark i) (G'.mark j) (p i).val (q j).val (.inl (G'.degree_mark j))).symm

variable {X Y Z X' Y' Z' : MarkedDG}

open MonoidalCategory

private def tensorArrow (a : X ⟶ Y) (b : X' ⟶ Y') :
    (X.dg ⊠ X'.dg).indexed ⟶ (Y.dg ⊠ Y'.dg).indexed :=
  (a.rep.tensor b.rep).markedMap

instance : MonoidalCategoryStruct MarkedDG where
  tensorObj X Y := (X.dg ⊠ Y.dg).indexed
  tensorHom := tensorArrow
  whiskerLeft X _ _ a := tensorArrow (𝟙 X) a
  whiskerRight a Y := tensorArrow a (𝟙 Y)
  tensorUnit := Morita.scalarAlgebra.indexed
  associator X Y Z := Q.mapIso (α_ X.dgCat Y.dgCat Z.dgCat)
  leftUnitor X := Q.mapIso (λ_ X.dgCat)
  rightUnitor X := Q.mapIso (ρ_ X.dgCat)

lemma tensor_obj (a : X ⟶ Y) (b : X' ⟶ Y') :
    (a ⊗ₘ b).obj = Prod.map a.obj b.obj := rfl

lemma marked_box (F : Morita.QuasiFunctor A C f) (G : Morita.QuasiFunctor B D g) :
    (F.tensor G).markedMap = F.markedMap ⊗ₘ G.markedMap := by
  have h := ComparesArrows.box
    (comparesArrows_one.mpr (rep_marked F.markedMap).symm)
    (comparesArrows_one.mpr (rep_marked G.markedMap).symm)
  simp only [Pi.one_apply, tensorCode_one] at h
  exact comparesArrows_one.mp h

lemma Comparison.tensor {a b : X ⟶ Y} {a' b' : X' ⟶ Y'}
    {p : X.Obj → ArrowUnit Y.dg} {p' : X'.Obj → ArrowUnit Y'.dg}
    (h : Comparison a b p) (h' : Comparison a' b' p') :
    Comparison (a ⊗ₘ a') (b ⊗ₘ b')
      (fun i => tensorCode (a.obj i.1) (a'.obj i.2) (p i.1) (p' i.2)) :=
  comparison_marked.mpr (ComparesArrows.box h h')

lemma tensor_map (a : X ⟶ Y) (b : X' ⟶ Y')
    {i k : X.Obj} {j l : X'.Obj} (x : X.dg.cohomHom i k) (y : X'.dg.cohomHom j l) :
    (a ⊗ₘ b).map (i := (i, j)) (j := (k, l)) (Morita.crossProduct x y) =
      Morita.crossProduct (a.map x) (b.map y) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  apply tag_inj
  rw [← Hom.monoidMap_tag]
  rw (occs := .pos [1]) [← marked_box]
  rw [Hom.monoidMap_tag]
  congr 1
  rw [marked_map, marked_map]
  erw [marked_map (F.tensor G)]
  exact Morita.Kunneth.crossProduct_h F G x y

lemma tensorUnitCode_val_of_tag {i k : I} {j l : J}
    {a : ArrowUnit A} {b : ArrowUnit B} {x : A.cohomHom i k} {y : B.cohomHom j l}
    (ha : RepresentsIso i k a) (hb : RepresentsIso j l b)
    (hx : ↑a = tag x) (hy : ↑b = tag y) :
    ↑(tensorCode i j a b) =
      tag (A := A ⊠ B) (i := (i, j)) (j := (k, l)) (Morita.crossProduct x y) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  obtain rfl : p.val = x := tag_inj hx
  obtain rfl : q.val = y := tag_inj hy
  rw [tensorCode_ofIso, val_ofIso, Morita.CohomologyIso.tensor_val]

lemma tensor_arrowUnit (a : X ⟶ Y) (b : X' ⟶ Y')
    {i k : X.Obj} {j l : X'.Obj} {p : ArrowUnit X.dg} {q : ArrowUnit X'.dg}
    (hp : RepresentsIso i k p) (hq : RepresentsIso j l q) :
    (a ⊗ₘ b).arrowUnit (tensorCode i j p q) =
      tensorCode (a.obj i) (b.obj j) (a.arrowUnit p) (b.arrowUnit q) := by
  obtain ⟨x, hx⟩ := hp.represents
  obtain ⟨y, hy⟩ := hq.represents
  apply Units.ext
  erw [Hom.val_arrowUnit, tensorUnitCode_val_of_tag hp hq hx.symm hy.symm,
    Hom.monoidMap_tag, tensor_map]
  exact (tensorUnitCode_val_of_tag (a.representsIso hp) (b.representsIso hq)
    (by rw [Hom.val_arrowUnit, ← hx, Hom.monoidMap_tag])
    (by rw [Hom.val_arrowUnit, ← hy, Hom.monoidMap_tag])).symm

section
variable {M N : Type} {E : Morita.IndexedCategory M} {H' : Morita.IndexedCategory N}

def tensorRestriction (P : Morita.Bimodule A E) (Q : Morita.Bimodule B H')
    (s : Morita.DGFunctor C E) (t : Morita.DGFunctor D H') :
    Morita.BimoduleMap ((P.resR s).tensor (Q.resR t)) ((P.tensor Q).resR (s.tensor t)) :=
  ⟨{
    f _ _ := CochainMap.id _
    left_natural _ _ _ _ _ := rfl
    right_natural := by
      intro k k' i z w
      have h := Morita.Kunneth.tensor_natural
        ((P.resR s).pairRight i.1 k'.1 k.1) ((Q.resR t).pairRight i.2 k'.2 k.2)
        (P.pairRight i.1 (s.obj k'.1) (s.obj k.1))
        (Q.pairRight i.2 (t.obj k'.2) (t.obj k.2))
        (CochainMap.id _) (s.map k.1 k'.1) (CochainMap.id _)
        (CochainMap.id _) (t.map k.2 k'.2) (CochainMap.id _)
        (fun _ _ => rfl) (fun _ _ => rfl) z w
      erw [Morita.Kunneth.map_ids, Morita.Kunneth.map_ids] at h
      exact h
  }⟩

lemma tensorRestriction_h (P : Morita.Bimodule A E) (Q : Morita.Bimodule B H')
    (s : Morita.DGFunctor C E) (t : Morita.DGFunctor D H')
    {i k} (x : ((P.resR s).tensor (Q.resR t)).cohomology i k) :
    (tensorRestriction P Q s t).mapCohomology x = x := by
  obtain ⟨_, _, rfl⟩ := Cochain.surj _ x
  rw [Morita.BimoduleMap.cl]
  exact Cochain.cl_congr _ rfl

private def pairClasses {R S : Cochain} (x : Morita.Cohomology R) (y : Morita.Cohomology S) :
    Morita.Cohomology (tensor R S) := Morita.crossProduct x y

private lemma tensorRestriction_cycle {P : Morita.Bimodule A C} {Q : Morita.Bimodule B D}
    {R : Morita.Bimodule A E} {S : Morita.Bimodule B H'}
    {s : Morita.DGFunctor C E} {t : Morita.DGFunctor D H'}
    (z : Morita.DerivedMap P (R.resR s)) (w : Morita.DerivedMap Q (S.resR t))
    {i j k l} (x : P.cohomology i k) (y : Q.cohomology j l) :
    ((z.tensor w).trans (tensorRestriction _ _ _ _).toZigzag).cohomMap
       (i := (i, j)) (j := (k, l)) (@Morita.crossProduct (P.c i k) (Q.c j l) x y) =
      @pairClasses (R.c i (s.obj k)) (S.c j (t.obj l)) (z.cohomMap x) (w.cohomMap y) := by
  rw [Morita.Zigzag.trans_cohomMap, Morita.BimoduleMap.toZigzag_h, tensorRestriction_h,
      Morita.Zigzag.tensor_cohomMap]
  exact (show Morita.crossProduct (z.cohomMap x) (w.cohomMap y) = pairClasses (z.cohomMap x)
      (w.cohomMap y) from rfl)

private lemma tensor_generator (F : Morita.QuasiFunctor A C f) (G : Morita.QuasiFunctor B D g)
    (i j) :
    (F.tensor G).mark (i, j) = @Morita.crossProduct (F.bimodule.c i (f i)) (G.bimodule.c j (g j))
      (F.mark i) (G.mark j) := rfl

lemma tensor_square (F : Morita.QuasiFunctor A C f) (G : Morita.QuasiFunctor B D g)
    (s : Morita.DGFunctor C E) (t : Morita.DGFunctor D H')
    (P : Morita.QuasiFunctor A E (fun i => s.obj (f i))) (Q : Morita.QuasiFunctor B H'
        (fun j => t.obj (g j)))
    (z : Morita.DerivedMap F.bimodule (P.bimodule.resR s)) (w : Morita.DerivedMap G.bimodule
        (Q.bimodule.resR t))
    (hz : ∀ i, z.cohomMap (F.mark i) = P.mark i) (hw : ∀ j, w.cohomMap (G.mark j) = Q.mark j) :
    (F.tensor G).markedMap ≫ strict (s.tensor t) = (P.tensor Q).markedMap := by
  refine post (C := E ⊠ H') (F.tensor G) (s.tensor t) (P.tensor Q)
    ((z.tensor w).trans (tensorRestriction _ _ s t).toZigzag) ?_
  rintro ⟨i, j⟩
  have h := tensorRestriction_cycle z w (F.mark i) (G.mark j)
  rw [hz, hw, pairClasses] at h
  rewrite [tensor_generator F G i j]
  erw [tensor_generator P Q i j]
  exact h

private lemma tensor_post_strict_aux (F : Morita.QuasiFunctor A C f) (G : Morita.QuasiFunctor B D g)
    (s : Morita.DGFunctor C E) (t : Morita.DGFunctor D H') :
    (F.tensor G).markedMap ≫ strict (s.tensor t) =
      ((F.compose (Morita.toQuasiFunctor s)).tensor
          (G.compose (Morita.toQuasiFunctor t))).markedMap := by
  exact tensor_square F G s t _ _ (restrictionUnit F.bimodule s) (restrictionUnit G.bimodule t)
    (fun i => restrictionUnit_h _ _ (F.mark i)) (fun j => restrictionUnit_h _ _ (G.mark j))

end

lemma tensor_post_strict (a : X ⟶ Y) (b : X' ⟶ Y')
    {U V : DG.DGCat} (s : Y.dgCat ⟶ U) (t : Y'.dgCat ⟶ V) :
    (a ⊗ₘ b) ≫ strict (s ⊗ₘ t) = (a ≫ strict s) ⊗ₘ (b ≫ strict t) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  have h := tensor_post_strict_aux F G (toFun s) (toFun t)
  rw [marked_box, marked_box, marked_comp, marked_comp] at h
  exact h

lemma tensor_ids (X Y : MarkedDG) :
    𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  rw [show 𝟙 X = X.dg.identity.markedMap by rfl, show 𝟙 Y = Y.dg.identity.markedMap by rfl,
    ← marked_box]
  rfl

lemma strict_tensor {A B C D : DG.DGCat} (s : A ⟶ C) (t : B ⟶ D) :
    strict (s ⊗ₘ t) = strict s ⊗ₘ strict t := by
  simpa only [tensor_ids, id_comp] using
    tensor_post_strict (𝟙 A.marked) (𝟙 B.marked) s t

lemma qff_strict {A B : DG.DGCat} (s : A ⟶ B) :
    QuasiFullyFaithful (strict s) ↔ ∀ i j, (s.map i j).QuasiIso :=
  (qff_marked _).trans (Morita.toQuasiFunctor_fullyFaithful_iff (toFun s))

private lemma qff_tensor_strict {A B C D : DG.DGCat} {s : A ⟶ C} {t : B ⟶ D}
    (hs : QuasiFullyFaithful (strict s)) (ht : QuasiFullyFaithful (strict t)) :
    QuasiFullyFaithful (strict (s ⊗ₘ t)) := by
  rw [qff_strict] at hs ht ⊢
  exact fun _ _ => Tensor.quasi _ _ (hs _ _) (ht _ _)

lemma tensor_comp (a : X ⟶ Y) (b : X' ⟶ Y') (c : Y ⟶ Z) (d : Y' ⟶ Z') :
    (a ⊗ₘ b) ≫ (c ⊗ₘ d) = (a ≫ c) ⊗ₘ (b ≫ d) := by
  obtain ⟨A, u, s, _, hs, h⟩ := straighten c
  obtain ⟨B, v, t, _, ht, k⟩ := straighten d
  refine (qff_tensor_strict hs.qff ht.qff).cancel (fun _ => rfl) ?_
  rw [assoc, tensor_post_strict, tensor_post_strict, assoc, assoc]
  have h₁ := (h.tensor k).pre (a ⊗ₘ b)
  rw [← strict_tensor, tensor_post_strict] at h₁
  exact h₁.symm.eq ((h.pre a).tensor (k.pre b)).symm

lemma QuasiFullyFaithful.of_comp {a : X ⟶ Y} {b : Y ⟶ Z}
    (hb : QuasiFullyFaithful b) (hc : QuasiFullyFaithful (a ≫ b)) : QuasiFullyFaithful a := by
  intro i j
  obtain h := hc i j
  rw [funext (comp_map a b)] at h
  exact (Function.Bijective.of_comp_iff' (hb _ _) _).mp h

lemma QuasiFullyFaithful.tensor {a : X ⟶ Y} {b : X' ⟶ Y'}
    (ha : QuasiFullyFaithful a) (hb : QuasiFullyFaithful b) : QuasiFullyFaithful (a ⊗ₘ b) := by
  obtain ⟨A, u, s, _, hs, h⟩ := straighten a
  obtain ⟨B, v, t, _, ht, k⟩ := straighten b
  apply (qff_tensor_strict hs.qff ht.qff).of_comp
  rw [tensor_post_strict]
  apply (h.tensor k).symm.qff
  rw [← strict_tensor]
  exact qff_tensor_strict (h.qff (ha.comp hs.qff)) (k.qff (hb.comp ht.qff))

lemma DKEquivalence.tensor {a : X ⟶ Y} {b : X' ⟶ Y'}
    (ha : DKEquivalence a) (hb : DKEquivalence b) : DKEquivalence (a ⊗ₘ b) where
  qff := ha.qff.tensor hb.qff
  cover i := by
    obtain ⟨x, _, p⟩ := ha.cover i.1
    obtain ⟨y, _, q⟩ := hb.cover i.2
    exact ⟨(x, y), _, p.tensorCode q⟩

end MarkedDG

end

end OAI.CategoryTheory.DG

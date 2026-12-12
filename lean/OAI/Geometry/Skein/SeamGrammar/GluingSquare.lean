import OAI.CategoryTheory.DG.GraphBaseChange.Transport
import OAI.CategoryTheory.UnmarkedTensorProduct
import OAI.Geometry.ExoticSphere.Width.CollarAction
import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.SeamAction.ExcisionLaws
import OAI.Geometry.Skein.SeamAction.GluingSquares
import OAI.Geometry.Skein.SeamAction.JoiningPieces

/-!
Comparison with a strictly exact square establishes the Beck–Chevalley property for the seam gluing
action.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.UnmarkedDG
open _root_.CategoryTheory Category GraphBaseChange

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J}

private lemma exists_representative (f : A.unindexed ⟶ B.unindexed) :
    ∃ g, ∃ G : BigradedDG.Morita.QuasiFunctor A B g, G.unmarked = f := by
  induction f using induction with | unnamed g G => exact ⟨g,G,rfl⟩

lemma invertible_of_iso {f : I → J} {F : BigradedDG.Morita.QuasiFunctor A B f}
    (h : IsIso F.unmarked) :
    MateSquare.Invertible F.bimodule.morita := by
  obtain ⟨g, G, q⟩ := exists_representative (inv F.unmarked)
  have a : (F.compose G).unmarked = A.identity.unmarked :=
    by rw [thenA,q,IsIso.hom_inv_id]; rfl
  have b : (G.compose F).unmarked = B.identity.unmarked :=
    by rw [thenA,q,IsIso.inv_hom_id]; rfl
  exact ⟨G.bimodule.morita, ⟨(eq_iff_bimoduleIso.mp a).some.derivedIso⟩,
      ⟨(eq_iff_bimoduleIso.mp b).some.derivedIso⟩⟩

private lemma backwardArrow (e : B.unindexed ≅ A.unindexed) :
    ∃ g, ∃ G : BigradedDG.Morita.QuasiFunctor A B g, G.unmarked = e.inv ∧
      MateSquare.Invertible G.bimodule.morita :=
  (exists_representative e.inv).imp fun _ h => h.imp fun _ q =>
    ⟨q, invertible_of_iso (by rw [q]; infer_instance)⟩

variable {A' B' C' D' : DG.DGCat}

private lemma changeRepresentatives
    {a : forgetMarks.obj A' ≅ A.unindexed} {b : forgetMarks.obj B' ≅ B.unindexed}
    {p} {P : BigradedDG.Morita.QuasiFunctor A (BigradedDG.Morita.IndexedCategory.ofCategory A') p}
    {q} {Q : BigradedDG.Morita.QuasiFunctor B (BigradedDG.Morita.IndexedCategory.ofCategory B') q}
    (h : P.unmarked = a.inv) (k : Q.unmarked = b.inv)
    {f} {F : BigradedDG.Morita.QuasiFunctor A B f} {f' : A' ⟶ B'}
    (t : forgetMarks.map f' ≫ b.hom = a.hom ≫ F.unmarked) :
    Nonempty (ComparisonIso P.bimodule Q.bimodule F.bimodule (graph f').bimodule) := by
  have e : (F.compose Q).unmarked = (P.compose (graph f')).unmarked := by
    rw [thenA, thenA, k, h, ← cancel_mono b.hom, assoc, b.inv_hom_id, comp_id]
    change _ = (a.inv ≫ forgetMarks.map f') ≫ b.hom
    rw [assoc, t, a.inv_hom_id_assoc]
  exact ⟨(eq_iff_bimoduleIso.mp e).some.derivedIso⟩

variable {K L : Type} {C : BigradedDG.Morita.IndexedCategory K}
  {D : BigradedDG.Morita.IndexedCategory L}

/-- Transport a strict `BeckChevalley` square through a cube commuting in `OAI.CategoryTheory.DG.UnmarkedDG`. -/
lemma transportSquare
    (a : forgetMarks.obj A' ≅ A.unindexed)
    (b : forgetMarks.obj B' ≅ B.unindexed)
    (c : forgetMarks.obj C' ≅ C.unindexed)
    (d : forgetMarks.obj D' ≅ D.unindexed)
    {s t v w} {S : BigradedDG.Morita.QuasiFunctor A B s} {T : BigradedDG.Morita.QuasiFunctor A C t}
    {V : BigradedDG.Morita.QuasiFunctor B D v} {W : BigradedDG.Morita.QuasiFunctor C D w}
    {s' : A' ⟶ B'} {t' : A' ⟶ C'} {v' : B' ⟶ D'} {w' : C' ⟶ D'}
    (hs : forgetMarks.map s' ≫ b.hom = a.hom ≫ S.unmarked)
    (ht : forgetMarks.map t' ≫ c.hom = a.hom ≫ T.unmarked)
    (hv : forgetMarks.map v' ≫ d.hom = b.hom ≫ V.unmarked)
    (hw : forgetMarks.map w' ≫ d.hom = c.hom ≫ W.unmarked)
    (bc : BeckChevalley s' t' v' w') :
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T V W, k.Exact := by
  obtain ⟨_, _, pa, ka⟩ := backwardArrow a
  obtain ⟨_, _, pb, kb⟩ := backwardArrow b
  obtain ⟨_, _, pc, kc⟩ := backwardArrow c
  obtain ⟨_, _, pd, kd⟩ := backwardArrow d
  exact (through_comparisonSquares
    (changeRepresentatives pa pb hs).some (changeRepresentatives pa pc ht).some
    (changeRepresentatives pb pd hv).some (changeRepresentatives pc pd hw).some
    ka kb kc kd
    ((square_exact_iff bc.sq.w).mpr bc)).imp fun _ => And.left

end CategoryTheory.DG.UnmarkedDG

namespace Geometry.Skein.SeamGrammar.GluingSquare
open _root_.CategoryTheory Category MonoidalCategory BraidedCategory OAI.CategoryTheory.DG

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

variable {A D D' E E' Z : CategoryTheory.BigradedDG.Morita.BundledCategory}

abbrev east (D : CategoryTheory.BigradedDG.Morita.BundledCategory) (f : Bifunctor A E' E) :
    D.tensorProduct (A.tensorProduct E') ⥤ₕ D.tensorProduct E :=
  D.identity.tensor f

abbrev west (E' : CategoryTheory.BigradedDG.Morita.BundledCategory) (g : Bifunctor A D D') :
    D.tensorProduct (A.tensorProduct E') ⥤ₕ D'.tensorProduct E' :=
  ((g.after (braidOp D A)).tensor E'.identity).after (assocInv D A E')

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.toQuasiFunctor
  CategoryTheory.BigradedDG.Morita.IndexedCategory.identity
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

variable (f : Bifunctor A E' E) (g : Bifunctor A D D')

lemma east_twin (x a y) (b : E'.cohomology y y) :
    (east D f).mapCohomology (tensorHom (D.one x) (tensorHom (A.one a) b)) =
      tensorHom (D.one x) (f.mapCohomology (tensorHom (A.one a) b)) := by
  rw [QuasiFunctor.tensor_tensorHom, identity_h]

lemma west_twin (x a y) (b : E'.cohomology y y) :
    (west E' g).mapCohomology (tensorHom (D.one x) (tensorHom (A.one a) b)) =
      tensorHom (D'.one (g.obj₂ a x)) b := by
  erw [QuasiFunctor.after_h, assocInv_tensorHom, QuasiFunctor.tensor_tensorHom, identity_h]
  change tensorHom ((g.after (braidOp D A)).mapCohomology ((D.tensorProduct A).one _)) _ = _
  rw [QuasiFunctor.h_one]
  rfl

def comparison (l : Bifunctor D E Z) (l' : Bifunctor D' E' Z)
    (k : Morita.QuasiFunctorSquare (east D f).underlying (west E' g).underlying l.underlying
        l'.underlying)
    (hk : k.Exact) :
    Morita.LocalNilpotence.ActionSquare l.underlying l'.underlying f.underlying where
  leftObj p := g.obj₂ p.2.1 p.1
  rightAction := (east D f).underlying
  leftAction := (west E' g).underlying
  square := k
  exact_square := hk
  rightAction_tensorId x a y b _ := east_twin f x a y b
  leftAction_tensorId x a y b _ := west_twin g x a y b

end Geometry.Skein.SeamGrammar.GluingSquare

namespace Geometry.Skein.SeamGrammar.GluingSquare
open _root_.CategoryTheory Category MonoidalCategory BraidedCategory OAI.CategoryTheory.DG

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.UnmarkedDG

attribute [local instance] DGCat.relativeDK

universe v u
variable {C : Type u} [SubstitutionSystem.{v} C]
variable {x y z w : TermContext C} {a d e : C}
variable {A B D D' E E' : CategoryTheory.BigradedDG.Morita.BundledCategory}

structure Alignment (P : SplitDiagram (TermContext C) DGCat) (x : TermContext C)
    (A : CategoryTheory.BigradedDG.Morita.BundledCategory) where
  iso : forgetMarks.obj (P.obj x) ≅ A.unmarked

variable {P : SplitDiagram (TermContext C) DGCat}
variable (h : P.Segal)

def Aligned (M : Alignment P x A) (N : Alignment P y B)
    (f : BarGluing.ActiveMap x y) (g : A ⥤ₕ B) : Prop :=
  forgetMarks.map (P.act f) ≫ N.iso.hom = M.iso.hom ≫ g.unmarked

lemma aligned_same (M : Alignment P x A) :
    Aligned M M (𝟙 _) A.identity := by
  rw [Aligned, SplitDiagram.act_id, forgetMarks.map_id, id_comp,
      CategoryTheory.BigradedDG.Morita.BundledCategory.identity_unmarked, comp_id]

def boxed (h : P.Segal) (c : ContextPartition x y z)
    (M : Alignment P y A) (N : Alignment P z B) :
    Alignment P x (A.tensorProduct B) :=
  have := strict_iso (h c.cuts)
  ⟨asIso (forgetMarks.map (P.splitPartition c)) ≪≫ (M.iso ⊗ᵢ N.iso)⟩

lemma boxed_hom (c : ContextPartition x y z)
    (M : Alignment P y A) (N : Alignment P z B) :
    (boxed h c M N).iso.hom = forgetMarks.map (P.splitPartition c) ≫ (M.iso.hom ⊗ₘ N.iso.hom) :=
  rfl

abbrev bundle (h : P.Segal)
    (M : Alignment P ctx⟦a⟧ A) (N : Alignment P x B) :=
  boxed h (ContextPartition.first a x) M N

lemma Aligned.verticalStack (c : ContextPartition x y z)
    {M : Alignment P y D} {N : Alignment P z E}
    {M' : Alignment P ctx⟦a⟧ D'} {N' : Alignment P w E'}
    {f : BarGluing.ActiveMap y ctx⟦a⟧} {g : BarGluing.ActiveMap z w}
    {F : D ⥤ₕ D'} {G : E ⥤ₕ E'}
    (p : Aligned M M' f F) (q : Aligned N N' g G) :
    Aligned (boxed h c M N) (bundle h M' N') (splitMap c f g) (F.tensor G) := by
  unfold Aligned at *
  erw [boxed_hom, boxed_hom, ← assoc, ← forgetMarks.map_comp, splitMap_split, forgetMarks.map_comp,
    assoc, strict_tensor, tensorHom_comp_tensorHom, p, q, ← tensorHom_comp_tensorHom,
    CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.tensor_unmarked, assoc]

lemma swapped (c : ContextPartition x y z)
    (M : Alignment P y A) (N : Alignment P z B) :
    (boxed h c M N).iso.hom ≫ (β_ A.unmarked B.unmarked).hom =
      (boxed h c.swap N M).iso.hom := by
  have g : P.splitPartition c.swap = P.splitPartition c ≫ (β_ _ _).hom := P.flip c.cuts
  conv_rhs => rw [boxed_hom, g, forgetMarks.map_comp, assoc]
  erw [boxed_hom, assoc, braiding_naturality]
  rfl

lemma Aligned.swapped (c : ContextPartition x y z)
    {M : Alignment P y A} {N : Alignment P z B} {O : Alignment P w D}
    {f : BarGluing.ActiveMap x w} {F : A.tensorProduct B ⥤ₕ D}
    (p : Aligned (boxed h c M N) O f F) :
    Aligned (boxed h c.swap N M) O f (F.after
        (CategoryTheory.BigradedDG.Morita.BundledCategory.braidOp B A)) := by
  unfold Aligned at *
  erw [p, CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.after_unmarked,
      CategoryTheory.BigradedDG.Morita.BundledCategory.braidOp_unmarked, ← assoc,
    GluingSquare.swapped]
  rfl

variable {t u v : TermContext C}

lemma boxed_left (c : ContextPartition t u z) (c' : ContextPartition u x y)
    (M : Alignment P x A) (N : Alignment P y B) (O : Alignment P z D) :
    (boxed h c (boxed h c' M N) O).iso.hom =
      forgetMarks.map (P.splitPartition c ≫ P.splitPartition c' ▷ P.obj z) ≫
        ((M.iso.hom ⊗ₘ N.iso.hom) ⊗ₘ O.iso.hom) := by
  conv_rhs =>
    rw [← tensorHom_id, forgetMarks.map_comp, assoc, strict_tensor, forgetMarks.map_id]
  erw [boxed_hom, boxed_hom, tensorHom_comp_tensorHom, id_comp]

lemma boxed_right (c : ContextPartition t x v) (c' : ContextPartition v y z)
    (M : Alignment P x A) (N : Alignment P y B) (O : Alignment P z D) :
    (boxed h c M (boxed h c' N O)).iso.hom =
      forgetMarks.map (P.splitPartition c ≫ P.obj x ◁ P.splitPartition c') ≫
        (M.iso.hom ⊗ₘ (N.iso.hom ⊗ₘ O.iso.hom)) := by
  conv_rhs =>
    rw [← id_tensorHom, forgetMarks.map_comp, assoc, strict_tensor, forgetMarks.map_id]
  erw [boxed_hom, boxed_hom, tensorHom_comp_tensorHom, id_comp]

variable (l : ContextPartition t u z) (l' : ContextPartition u x y)
    (r : ContextPartition t x v) (r' : ContextPartition v y z)
    (e₁ : l.fst ≫ l'.fst = r.fst)
    (e₂ : l.fst ≫ l'.snd = r.snd ≫ r'.fst)
    (e₃ : r.snd ≫ r'.snd = l.snd)
include e₁ e₂ e₃

lemma bent
    (M : Alignment P x A) (N : Alignment P y B) (O : Alignment P z D) :
    (boxed h r M (boxed h r' N O)).iso.hom ≫
        (α_ A.unmarked B.unmarked D.unmarked).inv =
      (boxed h l (boxed h l' M N) O).iso.hom := by
  have g : P.splitPartition r ≫ P.obj x ◁ P.splitPartition r' =
      (P.splitPartition l ≫ P.splitPartition l' ▷ P.obj z) ≫ (α_ _ _ _).hom :=
    by rw [assoc]; exact (P.coassoc l'.cuts r'.cuts l.cuts r.cuts e₁ e₂ e₃).symm
  apply (Iso.comp_inv_eq _).mpr
  erw [boxed_right, g, forgetMarks.map_comp, assoc]
  conv_rhs => rw [boxed_left, assoc]
  erw [associator_naturality]
  rfl

lemma Aligned.bent
    {M : Alignment P x A} {N : Alignment P y B} {O : Alignment P z D}
    {Q : Alignment P w E}
    {f : BarGluing.ActiveMap t w} {F : (A.tensorProduct B).tensorProduct D ⥤ₕ E}
    (p : Aligned (boxed h l (boxed h l' M N) O) Q f F) :
    Aligned (boxed h r M (boxed h r' N O)) Q f
      (F.after (CategoryTheory.BigradedDG.Morita.BundledCategory.assocInv A B D)) := by
  unfold Aligned at *
  erw [p, CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.after_unmarked,
      CategoryTheory.BigradedDG.Morita.BundledCategory.assocInv_unmarked]
  conv_rhs => rw [← assoc]
  erw [GluingSquare.bent h l l' r r' e₁ e₂ e₃]

end Geometry.Skein.SeamGrammar.GluingSquare

namespace Geometry.Skein.SeamGrammar.GluingSquare
open _root_.CategoryTheory Category MonoidalCategory BraidedCategory OAI.CategoryTheory.DG

open EnhancedSewing Collar OAI.CategoryTheory.DG.UnmarkedDG

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {B : SpatialAlgebra.PhasePair}
    {P : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan (B.globalDiagram h) P) (R : B.Reflection)

variable {a b c : BoundaryColor h}

abbrev fiberCategory (R : B.Reflection) (a : BoundaryColor h) : CategoryTheory.BigradedDG.Morita.BundledCategory :=
  ⟨_, R.diskAction.C a.site⟩

abbrev binaryAction (f : BinaryExpression a b c) :
    CategoryTheory.BigradedDG.Morita.BundledCategory.Bifunctor (fiberCategory R a)
      (fiberCategory R b) (fiberCategory R c) :=
  ⟨_, R.diskAction.binaryOp f.two⟩

abbrev binaryMove (f : BinaryExpression a b c) :
    BarGluing.ActiveMap ctx⟦a, b⟧ ctx⟦c⟧ :=
  ⟨_, f.erased⟩

def affineProfiles
    (S : ComparisonSpan (B.globalDiagram h) P) (R : B.Reflection)
    (a : BoundaryColor h) : Alignment P ctx⟦a⟧ (fiberCategory R a) :=
  have := strict_iso (S.dk_toClasses a)
  have := strict_iso (S.dk_toGeometric a)
  ⟨(asIso (forgetMarks.map (S.toClasses a))).symm ≪≫ asIso (forgetMarks.map (S.toGeometric a))⟩

lemma comparison_comm (a : BoundaryColor h) :
    forgetMarks.map (S.toClasses a) ≫ (affineProfiles S R a).iso.hom =
      forgetMarks.map (S.toGeometric a) := by
  have := strict_iso (S.dk_toClasses a)
  exact IsIso.hom_inv_id_assoc ..

lemma pair_affineProfiles (k : P.Segal) (a b : BoundaryColor h) :
    forgetMarks.map (S.toClassesPair a b) ≫
      (bundle k (affineProfiles S R a) (affineProfiles S R b)).iso.hom =
    forgetMarks.map (S.separate a b ≫ (S.toGeometric a ⊗ₘ S.toGeometric b)) := by
  rw [boxed_hom, ← assoc, ← forgetMarks.map_comp, ← S.separate_toClasses,
    forgetMarks.map_comp, assoc, strict_tensor]
  conv_rhs => rw [forgetMarks.map_comp, strict_tensor]
  erw [tensorHom_comp_tensorHom]
  exact congrArg (fun t => forgetMarks.map (S.separate a b) ≫ t)
    (congrArg₂ (fun u v => u ⊗ₘ v) (comparison_comm S R a) (comparison_comm S R b))

lemma fuse_raw (f : BinaryExpression a b c) :
    forgetMarks.map (S.binaryMap f) ≫ forgetMarks.map (S.toGeometric c) =
      forgetMarks.map (S.separate a b ≫ (S.toGeometric a ⊗ₘ S.toGeometric b)) ≫
        (binaryAction R f).unmarked := by
  have h : MarkedDG.strict (S.binaryMap f) ≫ MarkedDG.strict (S.toGeometric c) =
      MarkedDG.strict (S.separate a b ≫ (S.toGeometric a ⊗ₘ S.toGeometric b)) ≫
        (R.diskAction.binaryOp f.two).markedMap := by
    conv_rhs => rw [R.diskAction_binary_markedMap, MarkedDG.strict_comp, MarkedDG.strict_tensor, assoc]
    erw [← S.separate_binaryAction, assoc, S.binaryAction_toGeometric]
  exact congrArg U.map h

lemma aligned_binaryAction (k : P.Segal) (f : BinaryExpression a b c) :
    Aligned (bundle k (affineProfiles S R a) (affineProfiles S R b)) (affineProfiles S R c)
      (binaryMove f) (binaryAction R f) := by
  have := strict_iso (S.dk_toClassesPair a b)
  unfold Aligned
  rw [← cancel_epi (forgetMarks.map (S.toClassesPair a b))]
  conv_rhs => rw [← assoc, pair_affineProfiles]
  erw [← assoc, ← forgetMarks.map_comp, ← S.binaryMap_toClasses,
    forgetMarks.map_comp, assoc, comparison_comm]
  exact fuse_raw S R f

end Geometry.Skein.SeamGrammar.GluingSquare

namespace Geometry.Skein.SeamGrammar.GluingSquare
open _root_.CategoryTheory Category MonoidalCategory BraidedCategory OAI.CategoryTheory.DG

open EnhancedSewing Collar OAI.CategoryTheory.DG.UnmarkedDG SeamAction

attribute [local instance] DGCat.relativeDK

section
universe v u
variable {C : Type u} [SubstitutionSystem.{v} C]
variable {P : SplitDiagram (TermContext C) DGCat}
variable (k : P.Segal)
variable {a d d' e e' : C}
variable {A D D' E E' : CategoryTheory.BigradedDG.Morita.BundledCategory}

variable (M : Alignment P ctx⟦a⟧ A)
    (N : Alignment P ctx⟦d⟧ D) (O : Alignment P ctx⟦e⟧ E)

abbrev triple (k : P.Segal)
    (M : Alignment P ctx⟦a⟧ A)
    (N : Alignment P ctx⟦d⟧ D) (O : Alignment P ctx⟦e⟧ E) :=
  boxed k (LeftRightSquare.component a d e) N (bundle k M O)

lemma Aligned.east (O' : Alignment P ctx⟦e'⟧ E')
    {f : BarGluing.ActiveMap ctx⟦a, e⟧ ctx⟦e'⟧} {F :
        CategoryTheory.BigradedDG.Morita.BundledCategory.Bifunctor A E E'}
    (p : Aligned (bundle k M O) O' f F) :
    Aligned (triple k M N O) (bundle k N O')
      (LeftRightSquare.east d f) (GluingSquare.east D F) :=
  Aligned.verticalStack k (LeftRightSquare.component a d e) (aligned_same N) p

lemma Aligned.west (N' : Alignment P ctx⟦d'⟧ D')
    {f : BarGluing.ActiveMap ctx⟦a, d⟧ ctx⟦d'⟧} {F :
        CategoryTheory.BigradedDG.Morita.BundledCategory.Bifunctor A D D'}
    (p : Aligned (bundle k M N) N' f F) :
    Aligned (triple k M N O) (bundle k N' O)
      (LeftRightSquare.west e f) (GluingSquare.west E F) := by
  let l := LeftRightSquare.object a d e
  let r := LeftRightSquare.component a d e
  refine Aligned.bent k l (ContextPartition.first a ctx⟦d⟧).swap r (ContextPartition.first a ctx⟦e⟧) ?_ ?_ ?_
      (Aligned.verticalStack k l (Aligned.swapped k _ p) (aligned_same O))
  all_goals
    apply TermContext.hom_ext
    intro i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  · exact SubstitutionSystem.var_sub (1 : Fin 2) _ l.fst.apart
  · trans SubstitutionSystem.var ctx⟦a, d, e⟧ (0 : Fin 3)
    · exact SubstitutionSystem.var_sub (0 : Fin 2) _ l.fst.apart
    · symm
      exact SubstitutionSystem.var_sub (0 : Fin 2) _ r.snd.apart
  · exact SubstitutionSystem.var_sub (1 : Fin 2) _ r.snd.apart

end

variable {h : PhaseMode} {B : SpatialAlgebra.PhasePair}
    {P : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (S : ComparisonSpan (B.globalDiagram h) P) (R : B.Reflection)
variable {a d d' e e' z : BoundaryColor h}

include S in
lemma enabled (k : P.Segal)
    (f : BinaryExpression a e' e)
    (g : BinaryExpression a d d')
    (l : BinaryExpression d e z)
    (l' : BinaryExpression d' e' z)
    (bc : BeckChevalley (P.act (LeftRightSquare.east d (binaryMove f)))
        (P.act (LeftRightSquare.west e' (binaryMove g)))
      (P.act (binaryMove l)) (P.act (binaryMove l'))) :
    Nonempty (CategoryTheory.BigradedDG.Morita.LocalNilpotence.ActionSquare
        (R.diskAction.binaryOp l.two) (R.diskAction.binaryOp l'.two)
        (R.diskAction.binaryOp f.two)) := by
  obtain ⟨sq, exact⟩ := transportSquare
    (triple k (affineProfiles S R a) (affineProfiles S R d) (affineProfiles S R e')).iso
    (bundle k (affineProfiles S R d) (affineProfiles S R e)).iso
    (bundle k (affineProfiles S R d') (affineProfiles S R e')).iso
    (affineProfiles S R z).iso
    (S := (east (fiberCategory R d) (binaryAction R f)).underlying)
    (T := (west (fiberCategory R e') (binaryAction R g)).underlying)
    (V := (binaryAction R l).underlying)
    (W := (binaryAction R l').underlying)
    (Aligned.east k _ _ _ _ (aligned_binaryAction S R k f))
    (Aligned.west k _ _ _ _ (aligned_binaryAction S R k g))
    (aligned_binaryAction S R k l)
    (aligned_binaryAction S R k l')
    bc
  exact ⟨comparison (binaryAction R f) (binaryAction R g) (binaryAction R l)
      (binaryAction R l') sq exact⟩

end Geometry.Skein.SeamGrammar.GluingSquare

namespace Geometry.Skein
open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing Collar SeamAction
open Manifold.Gluing Manifold.Cutting
open SeamGrammar SeamGrammar.GluingSquare

variable [BarGluing.HasBarGluing]
variable {h : PhaseMode} {P : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

namespace SeamAction.ExcisionLaws

omit [BarGluing.HasBarGluing] in
private lemma across {Y : Manifold.Collars.OrientedManifold 2} (R : CutFamily Y)
    (k : (R.splitDiagram h).Pair)
    {x y : TermContext (R.splitDiagram h).toSeam.Color} (f : BarGluing.ActiveMap x y) :
    (R.testPair P k).act f = P.act (((R.cutAction h).twoSplitDiagrams k).map f) := rfl

lemma loading (H : ExcisionLaws P)
    {Y : Manifold.Collars.OrientedManifold 2} {W E : BoundaryPiece Y} (s : Cutting W E)
    (p q : SurfacePoints h Y) (u : SideAttachment true) (v : SideAttachment false) :
    TwoSidedBeckChevalley (P.act (LeftRightSquare.east (W.west p)
          (binaryMove (E.rightAttachment p q u))))
      (P.act (LeftRightSquare.west (E.east q) (binaryMove (W.leftAttachment p q v))))
      (P.act (binaryMove (s.pair p))) (P.act (binaryMove (s.pair q))) := by
  let k : (s.splitDiagram h).Pair := ⟨(), (), fun _ => trivial⟩
  have bc := BarGluing.HasBarGluing.join_span trivial (H.segal_testPair s.cutFamily k)
    (H.rigid s.cutFamily k) (H.excises s.cutFamily k) p q
  simp only [across] at bc
  rw [(s.cutAction h).splitDiagrams_left k p q p u,
    (s.cutAction h).splitDiagrams_right k q p q v,
    (s.cutAction h).splitDiagrams_close k trivial p,
    (s.cutAction h).splitDiagrams_close k trivial q] at bc
  exact bc

end SeamAction.ExcisionLaws

attribute [local instance] DGCat.relativeDK

namespace Collar.ComparisonSpan

variable {B : SpatialAlgebra.PhasePair}

lemma nonempty_actionSquare (S : ComparisonSpan (B.globalDiagram h) P) (R : B.Reflection)
    (k : P.Segal) (H : ExcisionLaws P)
    {Y : Manifold.Collars.OrientedManifold 2} {W E : BoundaryPiece Y} (s : Cutting W E)
    (p q : SurfacePoints h Y) (u : SideAttachment true) :
    Nonempty (CategoryTheory.BigradedDG.Morita.LocalNilpotence.ActionSquare
        (R.diskAction.binaryOp (s.pair p).two) (R.diskAction.binaryOp (s.pair q).two)
      (R.diskAction.binaryOp (E.rightAttachment p q u).two)) := by
  obtain ⟨d, -⟩ := SeamNormalization.Depth.exists_lt (show (0 : ℝ) < 1 from zero_lt_one)
  exact enabled S R k (E.rightAttachment p q u) (W.leftAttachment p q (d.step false)) (s.pair p)
    (s.pair q) (H.loading s p q u (d.step false)).fst

variable {P : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}

theorem curves (S : ComparisonSpan (B.globalDiagram .lifted) P) (R : B.Reflection)
    (k : P.Segal) (H : ExcisionLaws P)
    {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
      {D E : Manifold.Collars.OrientedBody b}
    (s : Manifold.Collars.OrientedCut Y D E) (p q : PhasedPoints .lifted b) :
    Nonempty (ExoticSphere.Width.CollarAction R.diskAction gluingSystem s p q) := by
  obtain ⟨d, -⟩ := SeamNormalization.Depth.exists_lt (show (0 : ℝ) < 1 from zero_lt_one)
  let p' : SurfacePoints .lifted E.frame := p
  let q' : SurfacePoints .lifted E.frame := q
  let u := d.step true
  obtain ⟨t⟩ := S.nonempty_actionSquare R k H s.span p' q' u
  refine ⟨⟨(intervalColor p' q').site, (E.side.rightAttachment p' q' u).two, ?_, t⟩⟩
  intro y g
  apply (E.side.eastAttaches p' q' u).two.core
  rintro ⟨⟨x, t⟩, e⟩
  exact g ⟨(x, deep true t), e⟩

end Collar.ComparisonSpan
end Geometry.Skein

end

end OAI

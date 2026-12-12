import OAI.Geometry.ExoticSphere.MeridianTrace.ExteriorDots

/-!
The endpoint actions and descent maps transfer the dot calculation to the cyclic closure of the
through object.
-/

namespace OAI.Geometry.ExoticSphere

/-! ## The exterior dot difference -/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

abbrev cyclicDiagram (p : s.Node) (F : SplitDiagram (TermContext s.Color) DGCat) :=
  indexDiagram p ⋙ F.barDiagram

variable {c : NullaryArrow p p} {l m : Cycles}

lemma matchesEndpointsEndpointAction (c : NullaryArrow p p) (d : Bool)
    (y : (F.obj (cycleRow p l)).Obj) :
    MatchesEndpoints F (endpointAction p l d) (letter c .zero) (generator F c .zero) y y := by
  refine ⟨rfl, ?_⟩
  unfold plug
  rw [← act_seq, ← atGenerator, endpointAction_unit, F.act_id]
  rfl

namespace GeneratorData
variable (B : GeneratorData F c) (z : generatorHoms F c through through)

abbrev endpointDot (d : Bool) (y : (F.obj (cycleRow p l)).Obj) : HomAt F y y :=
  (labelTransport B.seg (matchesEndpointsEndpointAction c d y)
      (matchesEndpointsEndpointAction c d y)).e z (identityClass y)

lemma endpointDot_mapsTensorTo (d : Bool) (y : (F.obj (cycleRow p l)).Obj) :
    MapsTensorTo F (endpointAction p l d) (letter c .zero) (letter c .zero) z (identityClass y)
      (B.endpointDot z d y) :=
  track_mapsTensorTo ..

include B in
lemma endpointDot_plain (d : Bool) {y y' : (F.obj (cycleRow p l)).Obj} (v : HomAt F y y') :
    MapsTensorTo F (endpointAction p l d) (letter c .zero) (letter c .zero)
      (unitLabel F c through) v v := by
  apply (MapsTensorTo.unit_iff B.seg rfl).mpr
  rw [endpointAction_unit, F.act_id]
  exact mapsClassTo_id _

lemma slide (d : Bool) {y y' : (F.obj (cycleRow p l)).Obj} (v : HomAt F y y') :
    v ◦ B.endpointDot z d y = B.endpointDot z d y' ◦ v :=
  swapMapsTensorTo B.seg (B.endpointDot_mapsTensorTo z d y) (B.endpointDot_plain d v)
    (B.endpointDot_plain d v) (B.endpointDot_mapsTensorTo z d y') (B.concentratedHoms _ _)
      (B.concentratedHoms _ _)

lemma endpointDot_deg (hg : z ∈ (generatorHoms F c through through).G DotAction.weight)
    (d : Bool) (y : (F.obj (cycleRow p l)).Obj) :
    B.endpointDot z d y ∈ (HomAt F y y).G weight := by
  have g :=
    (labelTransport B.seg (matchesEndpointsEndpointAction c d y)
        (matchesEndpointsEndpointAction c d y)).deg hg
    ((Morita.IndexedCategory.ofCategory (F.obj (cycleRow p l))).one_degree y)
  rw [add_zero] at g
  exact g

abbrev split (y : (F.obj (cycleRow p l)).Obj) :=
  B.endpointDot z false y - B.endpointDot z true y

lemma split_slide {y y' : (F.obj (cycleRow p l)).Obj} (v : HomAt F y y') :
    B.split z y' ◦ v = v ◦ B.split z y := by
  unfold split
  rw [map_sub, map_sub, GeneratorData.slide, GeneratorData.slide]
  rfl

lemma endpointDot_moves (d : Bool) (f : l ⟶ m) (hf : ∀ i, f i = 0 ↔ i = 0)
    (y : (F.obj (cycleRow p l)).Obj) :
    (inducedHomologyMap (F.act (indexMap p f))).map y y (B.endpointDot z d y) =
      B.endpointDot z d ((F.act (indexMap p f)).obj y) := by
  have t : MapsClassTo (F.act (indexMap p f)) (identityClass y)
      (identityClass ((F.act (indexMap p f)).obj y)) := MapsTo.unit rfl
  apply MapsTo.image
  apply (MapsTensorTo.post B.seg (B.endpointDot_mapsTensorTo z d y)).mp
  rw [endpointAction_along _ _ _ hf]
  exact (MapsTensorTo.pre_right B.seg rfl rfl t).mp (B.endpointDot_mapsTensorTo z d _)

lemma split_moves (f : l ⟶ m) (hf : ∀ i, f i = 0 ↔ i = 0)
    (y : (F.obj (cycleRow p l)).Obj) :
    (inducedHomologyMap (F.act (indexMap p f))).map y y (B.split z y) =
      B.split z ((F.act (indexMap p f)).obj y) := by
  rw [split, CochainMap.map_sub, B.endpointDot_moves z _ f hf, B.endpointDot_moves z _ f hf]

lemma split_lost (f : l ⟶ m) (hf : ∀ i, f i ≠ 0)
    (y : (F.obj (cycleRow p l)).Obj) :
    (inducedHomologyMap (F.act (indexMap p f))).map y y (B.split z y) = 0 := by
  rw [split, CochainMap.map_sub, sub_eq_zero]
  apply MapsTo.image
  apply (MapsTensorTo.post B.seg (B.endpointDot_mapsTensorTo z false y)).mp
  rw [endpointAction_across _ _ hf]
  exact MapsTensorTo.postcompose (B.endpointDot_mapsTensorTo z true y) (map_mapsTo _ _)

private lemma slide_fixed {A : DGCat} {a : A.Obj} (j : CohomologyIso A a a)
    {x y x' y' : GradedHom A a a} (t : CohomologyIso.Via j j x y)
    (hx : x = x') (hy : y = y') (c : j.morphism ◦ x' = x' ◦ j.morphism) :
    y' - x' = 0 := by
  cases hx; cases hy
  exact sub_eq_zero.mpr (j.cut_pre (t.symm.trans c))

lemma split_x {x : ModuleObject p F} (r : ActionComparison B x) :
    B.split (l := one) z x = 0 := by
  have L : B.leftPath x z = B.endpointDot (l := one) z false x := by
    have e := B.endpointDot_mapsTensorTo (l := one) z false x
    rw [endpointAction_vertexL] at e
    exact MapsTensorTo.uniq B.seg (B.walk_mapsTensorTo x z) e
  have R : B.rightPath x z = B.endpointDot (l := one) z true x := by
    have e := B.endpointDot_mapsTensorTo (l := one) z true x
    rw [endpointAction_vertexR] at e
    exact MapsTensorTo.uniq B.seg (B.run_mapsTensorTo x z) e
  exact slide_fixed (A := moduleValue p F) (a := x) (r.leftRightIso through) (r.natural z)
    R L (B.slide (l := one) z true _)

open ActionComparison

variable (x : ModuleObject p F)

lemma find_endpointDot (a b : Diagram) (d : Bool) :
    MapsTensorTo F (BarGluing.consMap (𝟙 _) (insertOp (letter c (multiplicity a))
          (ModuleContext p)) ≫ endpointAction p two d)
      (letter c (multiplicity through)) (letter c (multiplicity through))
      z (identityClass (diagramRightAction c x b))
      (B.endpointDot z d (l := two) (markedPair c x (a, b))) :=
  (MapsTensorTo.pre_right B.seg rfl rfl
    (MapsTo.unit (show (F.act _).obj _ = markedPair c x (a, b) from rfl))).mp
    (B.endpointDot_mapsTensorTo z d (l := two) _)

lemma pairValueW (a b : Diagram) :
    (pairMap B x).map (a, b) (a, b) (keyW (a := a) (a' := a) b (B.multiplication.leftAction a z)) =
      B.endpointDot (l := two) z false (markedPair c x (a, b)) := by
  have t :
      MapsClassTo (F.act (𝟙 _)) (identityClass (diagramRightAction c x b))
        (identityClass (diagramRightAction c x b)) := by
    rw [F.act_id]; exact mapsClassTo_id _
  have e := B.find_endpointDot z x a b false
  rw [endpointAction_pairValueL, ← Category.comp_id (BarGluing.consMap ..)] at e
  have h := (MapsTensorTo.pre B.seg rfl rfl (B.pair_rσ z a) t).mpr e
  rw [rσ_letter] at h
  have h' :=
    (keyW_mapsTensorTo x B (𝟙 _) (a := a) (a' := a) (B.multiplication.leftAction a z) b _).mpr h
  rw [actionHomology, F.act_id, inducedHomologyMap_id, Category.comp_id] at h'
  exact h'.image

lemma pairValueE (a b : Diagram) :
    (pairMap B x).map (a, b) (a, b) (keyE (b := b) (b' := b) a (B.multiplication.rightAction b z)) =
      B.endpointDot (l := two) z true (markedPair c x (a, b)) := by
  have e := B.find_endpointDot z x a b true
  rw [endpointAction_pairValueR] at e
  have g := (MapsTensorTo.post B.seg (B.right_east x b z)).mp e
  have h : MapsTensorTo F (𝟙 _) (letter c (multiplicity a)) (letter c (multiplicity a))
      (unitLabel F c a) (B.rightPath x (a := multiplicity b) (a' := multiplicity b) (B.multiplication.rightAction b z))
      (B.endpointDot (l := two) z true (markedPair c x (a, b))) := by
    apply (MapsTensorTo.unit_iff B.seg rfl).mpr
    rw [atGenerator, Category.comp_id]
    exact g
  have h' :=
    (keyE_mapsTensorTo x B (𝟙 _) a (b := b) (b' := b) (B.multiplication.rightAction b z) _).mpr h
  rw [actionHomology, F.act_id, inducedHomologyMap_id, Category.comp_id] at h'
  exact h'.image

lemma split_dotDifference (k : Diagram × Diagram) :
    (pairMap B x).map k k (DiagonalCategory.dotDifference B.multiplication z k) =
      B.split (l := two) z (markedPair c x k) := by
  obtain ⟨a, b⟩ := k
  rw [DiagonalCategory.dotDifference, CochainMap.map_sub]
  exact congr (congrArg (· - ·) (B.pairValueW z x a b)) (B.pairValueE z x a b)

end GeneratorData
end CyclicAction
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

section
variable {A B : DGCat}

abbrev subcategory (P : A.Obj → Prop) := fullOnObjects (Subtype.val (p := P))

abbrev view (P : A.Obj → Prop) := fullInclusion (Subtype.val (p := P))

abbrev restrictImage (P : B.Obj → Prop) (f : A ⟶ B) (h : ∀ a, P (f.obj a)) :
    A ⟶ subcategory P where
  obj a := ⟨_, h a⟩
  map := f.map
  map_unit := f.map_unit
  map_comp := f.map_comp

lemma view_monic (P : B.Obj → Prop) {f g : A ⟶ subcategory P} (h : f ≫ view P = g ≫ view P) :
    f = g := by
  have lemma' (x y : A ⟶ B) (i : ∀ a, P (x.obj a)) (j : ∀ a, P (y.obj a)) (e : x = y) :
      restrictImage P x i = restrictImage P y j := by cases e; rfl
  exact lemma' _ _ (fun a => (f.obj a).2) (fun a => (g.obj a).2) h

variable {I : Type} [SmallCategory I] (Y : I ⥤ DGCat)
  (P : (n : I) → (Y.obj n).Obj → Prop)
  (h : ∀ {n m} (f : n ⟶ m), ∀ y, P n y → P m ((Y.map f).obj y))

abbrev fullSubdiagram : I ⥤ DGCat where
  obj n := subcategory (P n)
  map {n m} f := restrictImage (P m) (view (P n) ≫ Y.map f) (fun y => h f _ y.2)
  map_id n := view_monic _ (congrArg (view (P n) ≫ ·) (Y.map_id n))
  map_comp {n _ _} f g := view_monic _ (congrArg (view (P n) ≫ ·) (Y.map_comp f g))

abbrev diagramInclusion : fullSubdiagram Y P h ⟶ Y where
  app n := view (P n)
  naturality _ _ _ := rfl

end

open Limits

namespace CyclicAction

variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

variable (c : NullaryArrow p p) (x : ModuleObject p F)

abbrev generatedSubdiagram : Cycles ⥤ DGCat :=
  fullSubdiagram (cyclicDiagram p F) (GeneratedObjects c x) (fun f _ h => h.moves f)

abbrev generatedInclusion : generatedSubdiagram c x ⟶ cyclicDiagram p F :=
  diagramInclusion ..

abbrev fold (w : Cocone (cyclicDiagram p F)) : Cocone (generatedSubdiagram c x) :=
  ⟨w.pt, generatedInclusion c x ≫ w.ι⟩

open OuterDotAction

abbrev center : (single () (generatedSubdiagram c x)).Obj := ⟨x, generatedObjects_initial⟩

abbrev generatorInclusion : FullOnPairs c x ⟶ pairObject () (generatedSubdiagram c x) :=
  restrictImage (GeneratedObjects c x two) (pairInclusion c x) generatedObjects_keys

variable {c x}

lemma ping_cyclicDiagram :
    pairFirst () (cyclicDiagram p F) = F.act (ℓμ p) :=
  congrArg F.act (indexMap_takeFirst p)

lemma pong_cyclicDiagram :
    pairLast () (cyclicDiagram p F) = F.act (ρμ p) :=
  congrArg F.act (indexMap_dropFirst p)

abbrev BalancedSquare (w : Cocone (cyclicDiagram p F)) :=
  BeckChevalley (F.act (ℓμ p)) (F.act (ρμ p)) (vertex () w) (vertex () w)

namespace ActionComparison

variable {B : GeneratorData F c} (r : ActionComparison B x)

include r in
lemma generatedSubdiagram_air (l) : CohomologyInZero ((generatedSubdiagram c x).obj l) :=
  fun a b => r.concentratedHoms_generatedObjects a.2 b.2

include r in
lemma generatedSubdiagram_span {w : Cocone (cyclicDiagram p F)} (h : BalancedSquare w) :
    Span (generatorInclusion c x) (fold c x w) := by
  have h' : BeckChevalley (pairFirst () (cyclicDiagram p F)) (pairLast () (cyclicDiagram p F))
      (vertex () w) (vertex () w) := by rw [ping_cyclicDiagram,pong_cyclicDiagram]; exact h
  exact VertexComparison.slice (F := (generatedInclusion c x).app one)
    (G := (generatedInclusion c x).app one) h'
    r.opens (fullInclusion_ff _) (fullInclusion_ff _) rfl rfl

abbrev liftedPairAction (B : GeneratorData F c) (x : ModuleObject p F) :=
  shiftMap (generatorInclusion c x) (liftedKunneth B x)

def generatedSubdiagram_leftRealization : DiagonalRealization B.multiplication
    (PullRepresentable (liftedPairAction B x) (inducedHomologyMap
          (pairFirst () (generatedSubdiagram c x))) (center c x)) := by
  change DiagonalRealization B.multiplication
    (PullRepresentable (pairMap B x) (inducedHomologyMap (pairFirst () (cyclicDiagram p F))) x)
  rw [ping_cyclicDiagram]
  exact r.leftRealization

def generatedSubdiagram_pm : OppositeRealization B.multiplication
    (PullCorepresentable (liftedPairAction B x) (inducedHomologyMap
          (pairLast () (generatedSubdiagram c x))) (center c x)) := by
  change OppositeRealization B.multiplication
    (PullCorepresentable (pairMap B x) (inducedHomologyMap (pairLast () (cyclicDiagram p F))) x)
  rw [pong_cyclicDiagram]
  exact r.pm

lemma prep_first {l m : Cycles} (f : l ⟶ m) (i) :
    (VertexString.prepend ()).map f i = 0 ↔ i = 0 := by
  cases i using Fin.cases with
  | zero => exact iff_of_true rfl rfl
  | succ i => exact iff_of_false (Fin.succ_ne_zero (f i)) (Fin.succ_ne_zero _)

lemma first_first (l : Cycles) (i) :
    (VertexString.first ()).app l i = 0 ↔ i = 0 :=
  iff_of_true rfl (Subsingleton.elim (α := Fin 1) _ _)

lemma drop_skips (l : Cycles) (i) :
    (VertexString.drop ()).app l i ≠ 0 := Fin.succ_ne_zero i

open DiagonalCategory

variable (z : generatorHoms F c through through) (gz : z ∈ (generatorHoms F c through through).G
    DotAction.weight)

variable (x) in
abbrev centralAction (gz : z ∈ (generatorHoms F c through through).G DotAction.weight)
    (l : Cycles) :
    CentralElement (cohomologyCategory ((generatedSubdiagram c x).obj l)) where
  value y := B.split z y.1
  homogeneous y := Submodule.sub_mem ((HomAt F y.1 y.1).G DotAction.weight)
    (B.endpointDot_deg z gz false y.1)
    (B.endpointDot_deg z gz true y.1)
  central {y y'} v := B.split_slide (y := y.1) (y' := y'.1) _ v

lemma centralAction_spreads {l m : Cycles} (f : l ⟶ m) (hf : ∀ i, f i = 0 ↔ i = 0) :
    (centralAction x (B := B) z gz l).PreservesDot (inducedHomologyMap
        ((generatedSubdiagram c x).map f)) (centralAction x (B := B) z gz m) :=
  fun y => B.split_moves z f hf y.1

lemma centralAction_lost {l m : Cycles} (f : l ⟶ m) (hf : ∀ i, f i ≠ 0) (y) :
    (inducedHomologyMap ((generatedSubdiagram c x).map f)).map y y
      ((centralAction x (B := B) z gz l).value y) = 0 :=
  B.split_lost z f hf y.1

private lemma annihilates_at {A B : DGCat} {f : A ⟶ B} {u : CentralElement A} {v : CentralElement B}
    (h : u.PreservesDot f v) {b} (hb : v.value b = 0) :
    u.Annihilates (pullRepresentable f b) := by
  intro a y
  change f.map a a (u.value a) ◦ y = _
  rw [h]
  exact (v.central y).trans (hb ▸ map_zero (composition y))

def outerAction (gz : z ∈ (generatorHoms F c through through).G DotAction.weight) :
    OuterDifference B.multiplication z (liftedPairAction B x) (center c x) where
  element _ := centralAction x (B := B) z gz _
  compatible {_ _} f := centralAction_spreads z gz ((VertexString.prepend ()).map f) (prep_first f)
  dot_comparison := B.split_dotDifference z x
  back l y := centralAction_lost (B := B) z gz ((VertexString.drop ()).app l) (drop_skips l) y
  front l := annihilates_at (v := centralAction x (B := B) z gz one)
    (centralAction_spreads z gz ((VertexString.first ()).app l) (first_first l))
    (B.split_x z r)

private def inducedHomologyMapOfEye {S : Morita.BundledCategory} {k : Multiplicity → S}
    {m : TensorLaw k}
    (P : S.cohomology (k .zero) (k .zero) → Type*)
    (o : DualityBases m)
    (q : ∀ z, Morita.Homogeneous DotAction.weight z → P z) :
    P (DiagonalCategory.dot o) :=
  q _ (DiagonalCategory.dot_gr _)

include r in
theorem moduleObject (th : UniversalFullFaithfulness) {w : Cocone (cyclicDiagram p F)}
    (h : BalancedSquare w) :
    Nonempty (Massey.NonzeroTriple (EndomorphismAlgebra ((vertex () w).obj x))) := by
  obtain ⟨o⟩ := B.nonempty_dualityBases
  exact OuterDotAction.gradedHom th r.generatedSubdiagram_air r.pairInclusion_air
    (r.generatedSubdiagram_span h) r.morita_pairing o
    r.generatedSubdiagram_leftRealization r.generatedSubdiagram_pm (inducedHomologyMapOfEye (m := B.multiplication)
      (fun z => OuterDifference B.multiplication z (liftedPairAction B x) (center c x)) o r.outerAction)

open _root_.CategoryTheory.Functor

variable {Z : DGCat}

include r in

theorem opus (th : UniversalFullFaithfulness)
    (t : F.barDiagram ⟶ (CategoryTheory.Functor.const _).obj Z)
    (bc : BeckChevalley (F.act (ℓμ p)) (F.act (ρμ p)) (SplitDiagram.leg t p)
        (SplitDiagram.leg t p)) :
    Nonempty (Massey.NonzeroTriple (EndomorphismAlgebra ((SplitDiagram.leg t p).obj x))) :=
  moduleObject (w := ⟨Z, whiskerLeft (indexDiagram p) t⟩) r th bc

end ActionComparison
end CyclicAction
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere

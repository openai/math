import OAI.CategoryTheory.DG.CupDuality.Presentation
import OAI.CategoryTheory.DG.FiberContraction
import OAI.Geometry.Skein.DiskDescent.RoofCriterion

/-!
Representability at single strands extends along the splitting maps to give universal cup classes.
-/

namespace OAI.CategoryTheory.DG.CupDuality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category GrassmannH Function

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam
open OAI.Geometry.Skein.MirrorComparison MonoidalCategory
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}

open OAI.Geometry.Skein.CupDescent

lemma unit_biuniversal :
    (𝟙_ TotalKernel).Biuniversal (a := ()) (b := ()) unitVec := by
  apply (TotalKernel.dkEquivalence_iso TotalKernel.diagUnit.hom).biuniversal.mp
  rw [TotalKernel.biuniversal_diag]
  have k : ident (𝟙_ DG.DGCat) () = unitVec :=
    (represents_one (BigradedDG.Morita.IndexedCategory.ofCategory (𝟙_ DG.DGCat)) ()).unique represents_unitVec
  have e :
      TotalKernel.mapEnvelopeH TotalKernel.diagUnit.hom (a := ()) (b := ()) unitVec =
        ident (𝟙_ DG.DGCat) () :=
    (arrow_id _).trans k.symm
  rw [e]
  exact invertibleClass_one _

lemma biuniversal_congr {X : TotalKernel} {a a' b b'} (ha : a = a') (hb : b = b')
    {m : X.EnvelopeFiberH a b} {n : X.EnvelopeFiberH a' b'}
    (h : HEq m n) (g : X.Biuniversal n) : X.Biuniversal m := by
  subst a b
  rw [eq_of_heq h]
  exact g

lemma slots (P : SpacedBoundaries h Y → Prop)
    (blank : ∀ x, IsEmpty (Slot x) → P x)
    (solo : ∀ {R} (a : Geometry.Skein.MirrorComparison.Color h Y R),
        P (Geometry.Skein.MirrorComparison.singleton a))
    (split : ∀ {x y z} {f : x ⟶ y} {g : x ⟶ z}, Cuts f g → P y → P z → P x)
    (x) : P x := by
  induction e : arity x generalizing x with
  | zero => exact blank x (arity_eq_zero.mp e)
  | succ n ih =>
    obtain ⟨i⟩ :=
      not_isEmpty_iff.mp (fun h => Nat.succ_ne_zero n (e.symm.trans (arity_eq_zero.mpr h)))
    obtain ⟨p, hp⟩ := ProjectionFrom.exists_live ({i} : Set (Slot x))
    obtain ⟨q, hq⟩ := ProjectionFrom.exists_live (live p.map)ᶜ
    have c : Cuts p.map q.map := ⟨p.good, q.good, hq⟩
    have one : arity p.obj = 1 := by
      rw [← p.inert.ncard_live, hp, Set.ncard_singleton]
    obtain ⟨a, h⟩ :=
      Geometry.Skein.DiskDescent.is_singleton p.obj rfl ((Nat.card_fin _).symm.trans one)
    exact split c (h.symm ▸ solo a) (ih _ (by have := c.arity; omega))

lemma surjective_obj : Surjective (eraseSpacing h Y).obj :=
  (IndexedBoundary.deformation h Y).surj_ordered (IndexedBoundary.keeps_forgetHeights h .spaced Y)

lemma surjective_active {x y : SpacedBoundaries h Y}
    {f : (eraseSpacing h Y).obj x ⟶ (eraseSpacing h Y).obj y} (hf : Active f) :
    ∃ g : x ⟶ y, Active g ∧ (eraseSpacing h Y).map g = f := by
  have : (eraseSpacing h Y).Full :=
    ((IndexedBoundary.deformation h Y).fiberHomotopy_ordered (IndexedBoundary.keeps_forgetHeights h .spaced Y)).full
  have t : PreservesSlots (eraseSpacing h Y) :=
    ((IndexedBoundary.forgetHeights h .spaced Y).orderedStrictOnSlots _).preservesSlots
  obtain ⟨g, rfl⟩ := (eraseSpacing h Y).map_surjective f
  exact ⟨g, fun i => (t.mem_live_map g i).mp (hf _), rfl⟩

lemma cover {A B U : DG.DGCat} (f : A ⟶ B) (g : A ⟶ U)
    (hf : DGCat.DKEquivalence f) (hg : DGCat.DKEquivalence g)
    {D : Type} (ear : D → A.Obj) (accept : D → Prop)
    (lift : ∀ i, ∃ d, g.obj (ear d) = g.obj i ∧ accept d)
    (b : B.Obj) :
    ∃ d, accept d ∧ ∃ x : GrassmannHomH B (f.obj (ear d)) b, IsInvertibleClass x := by
  obtain ⟨i, y, t⟩ := hf.2.invertibleClass b
  obtain ⟨d, u, l⟩ := lift i
  obtain ⟨_, v, -⟩ := lift_homologyIso hg.1 u.symm
  exact ⟨d, l, _, t.mul (v.via f)⟩

variable [IntervalOperations] {F : GlobalDiagram h} {t : ComparisonSpan (framedDiagram Y F)}
    (s : IsLocal F) (ready : t.CofibrantPresentation)
    {A N : UnframedDiagram h Y} {G : KernelDiagram A N}
    {f : t.B ⟶ below.obj A} {g : reversedDiagram t.B ⟶ below.obj N}
    {r : Mirror F} {e : CupSystem r}
    {m : MarkedSection (t.alignedObjects (mirrorIso Y r)) G f g}
    (hf : WeakEq f) (hg : WeakEq g) (sharp : CompatibleWithCuts G)
      (ann : m.CompatibleWithComparison e)

include s ready hf hg sharp ann

lemma biuniversal (x : SpacedBoundaries h Y) :
    ∀ d l, (kernelPair G x).Biuniversal (m.get (x := x) d l) := by
  refine slots (fun x => ∀ d l, (kernelPair G x).Biuniversal (m.get (x := x) d l)) ?_ ?_ ?_ x
  · intro x u d l
    apply (TotalKernel.dkEquivalence_iso (G.total.unit
          ((eraseSpacingS ..).blank x u)).hom).biuniversal.mp
    exact biuniversal_congr rfl rfl (m.unit u d l) unit_biuniversal
  · intro P a d l
    obtain ⟨_, k⟩ := exists_fiberComparison a s ready hf hg ann
    exact (k d l).2
  · intro x y z p q c i j d l
    have polished : TotalKernel.DKEquivalence (G.total.split ((eraseSpacingS ..).cuts c)) :=
      ⟨(segal hf).mp (segal_base ready) c,
       (segal hg).mp ((segal_base ready).pull (leadRS ..)) c, sharp _⟩
    exact polished.biuniversal.mp
      (biuniversal_congr (((positive t.B).comp (.hom f)).split c d)
        (((Geometry.Skein.MirrorComparison.negative t.B).comp (.hom g)).split c d)
        (m.split c d l) ((i _ _).tensor (j _ _)))

lemma biuniversal_map {x y : SpacedBoundaries h Y} {a : x ⟶ y} (u : Active a) d l :
    (kernelPair G y).Biuniversal (TotalKernel.mapEnvelopeH
        (G.total.map ((eraseSpacingS ..).active u)) (m.get d l)) :=
  biuniversal_congr (((positive t.B).comp (.hom f)).map u d |>.symm)
    (((Geometry.Skein.MirrorComparison.negative t.B).comp (.hom g)).map u d |>.symm)
    (m.map u d l) (biuniversal s ready hf hg sharp ann y _ _)

omit [IntervalOperations] s hg sharp ann in
lemma exists_left_iso (r : Mirror F) {x : SpacedBoundaries h Y} (i : ((below.obj A).obj x).Obj) :
    ∃ d, (t.alignedObjects (mirrorIso Y r)).accepts d ∧
      ∃ z : GrassmannHomH ((below.obj A).obj x) (frontSide f x d) i, IsInvertibleClass z :=
  cover (f.app x) (t.main.app x) (hf x) (t.main_we x)
    (positive t.B).obj _ (fun _ => choose_alignedObjects r t ready.surj _) i

omit [IntervalOperations] s hf sharp ann in
lemma exists_right_iso (r : Mirror F) {x : SpacedBoundaries h Y} (i : ((below.obj N).obj x).Obj) :
    ∃ d, (t.alignedObjects (mirrorIso Y r)).accepts d ∧
      ∃ z : GrassmannHomH ((below.obj N).obj x) (reverseSide g x d) i, IsInvertibleClass z := by
  let j := t.i (mirrorIso Y r)
  refine cover (g.app x) (DGCat.rotate (j.app x)) (hg x)
    (DGCat.rotate_dk (t.i_we _ x)) (Geometry.Skein.MirrorComparison.negative t.B).obj _ ?_ i
  intro b
  obtain ⟨d, h, l⟩ := choose_alignedObjects r t ready.surj ((j.app x).obj b)
  exact ⟨d, Eq.trans l h, l⟩

theorem birepresentableDiagram : TotalKernel.BirepresentableDiagram G.total where
  split := @sharp
  birepresentable x := by
    obtain ⟨x, rfl⟩ := surjective_obj x
    constructor
    · intro i
      obtain ⟨d, l, _, k⟩ := exists_left_iso ready hf r (x := x) i
      exact ⟨_, _, (biuniversal s ready hf hg sharp ann x d l).by_left k⟩
    · intro i
      obtain ⟨d, l, _, k⟩ := exists_right_iso ready hg r (x := x) i
      exact ⟨_, _, (biuniversal s ready hf hg sharp ann x d l).by_right k⟩

  preservesBiuniversal {x y a} u := by
    obtain ⟨x, rfl⟩ := surjective_obj x
    obtain ⟨y, rfl⟩ := surjective_obj y
    obtain ⟨a, h, rfl⟩ := surjective_active u
    apply TotalKernel.preservesBiuniversal_of_left
    intro i
    obtain ⟨d, l, k⟩ := exists_left_iso ready hf r (x := x) i
    exact ⟨_, _, (DGCat.isomorphicH₀_iff_exists_invertibleClass _ _).mpr k, _,
        biuniversal s ready hf hg sharp ann x d l,
      biuniversal_map s ready hf hg sharp ann h d l⟩

end

end OAI.CategoryTheory.DG.CupDuality

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.CupDuality
open _root_.CategoryTheory Category GrassmannH Function

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam
open OAI.Geometry.Skein.MirrorComparison MonoidalCategory
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}

variable [IntervalOperations] {F : GlobalDiagram h} {t : ComparisonSpan (framedDiagram Y F)}
    {r : Mirror F} {e : CupSystem r}

abbrev matchable (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F)) :=
  t.alignedObjects (mirrorIso Y r)

omit [IntervalOperations] in
lemma agrees (ready : t.CofibrantPresentation) :
    IsoFamily.Agrees (matchable r t) (dualObjectMap t.B) (positive t.B)
      (t.i (mirrorIso Y r)) t.main where
  aligns _ l := l
  covers k := choose_alignedObjects r t ready.surj k

variable {k : CommonTarget t} (m : k.ComparisonSection r)

section
omit [IntervalOperations]

lemma diagSplit_fiberHom {X Y Z : DG.DGCat} (f : X ⟶ Y ⊗ Z)
    (a b : X.Obj) :
    TotalKernel.fiberHom (TotalKernel.diagSplit f) a b = f.map b a := rfl

lemma diagSplit_mapH {X Y Z : DG.DGCat} (f : X ⟶ Y ⊗ Z)
    {a b : X.Obj} (i : (TotalKernel.diag.obj X).EnvelopeFiberH a b) :
    TotalKernel.mapEnvelopeH (TotalKernel.diagSplit f) i = via f (a := b) (b := a) i := by
  unfold TotalKernel.mapEnvelopeH
  unfold via
  exact congrArg (fun z => GrassmannH.arrow z i) (diagSplit_fiberHom f a b)

lemma tensorFiberH_eq {X Y : DG.DGCat} {a b : X.Obj} {c d : Y.Obj}
    (i : (TotalKernel.diag.obj X).EnvelopeFiberH a b)
    (j : (TotalKernel.diag.obj Y).EnvelopeFiberH c d) :
    TotalKernel.tensorFiberH i j = GrassmannH.tensorHom (a := b) (b := a) (i := d) (j := c) i j :=
      rfl

lemma into_diag {X Y Z : DG.DGCat} (f : X ⟶ Y ⊗ Z)
    {a b a' b' a'' b''}
    (i : (TotalKernel.diag.obj X).EnvelopeFiberH a b)
    (j : (TotalKernel.diag.obj Y).EnvelopeFiberH a' b')
    (k : (TotalKernel.diag.obj Z).EnvelopeFiberH a'' b'')
    (h : HEq (TotalKernel.mapEnvelopeH (TotalKernel.diagSplit f) i)
        (TotalKernel.tensorFiberH j k)) :
    HEq (via (S := X) f (a := b) (b := a) i)
      (GrassmannH.tensorHom (A := Y) (B := Z) (a := b') (b := a') (i := b'') (j := a'') j k) :=
  by rw [diagSplit_mapH,tensorFiberH_eq] at h; exact h

lemma map_isoFamily {J : Type} [SmallCategory J] [HasProjections J]
    (T : SplitDiagram J DG.DGCat) {x y z} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    {a b a' b' a'' b''}
    (i : TotalKernel.EnvelopeFiberH (T.diagonal.total.obj x) a b)
    (j : TotalKernel.EnvelopeFiberH (T.diagonal.total.obj y) a' b')
    (k : TotalKernel.EnvelopeFiberH (T.diagonal.total.obj z) a'' b'')
    (h : HEq (TotalKernel.mapEnvelopeH (T.diagonal.total.split c) i)
        (TotalKernel.tensorFiberH j k)) :
    HEq (via (S := T.obj x) (T.split c) (a := b) (b := a) i)
      (GrassmannH.tensorHom (A := T.obj y) (B := T.obj z) (a := b') (b := a') (i := b'')
          (j := a'') j k) :=
  into_diag (T.split c) i j k h

end

def comparisonFamily (ok : ∀ {x} d l, (kernelPair k.T.diagonal x).Biuniversal
      (m.get (x := x) d l)) :
    IsoFamily (matchable r t) (dualObjectMap t.B) (positive t.B)
      k.left k.right where
  component d l := m.get d l
  invertible d l := TotalKernel.biuniversal_diag.mp (ok d l)
  natural u d l := (m.map u d l :)
  cut c d l := (map_isoFamily k.T ((Geometry.Skein.CupDescent.eraseSpacingS ..).cuts c)
    (m.get d l) (m.get _ ((matchable r t).fst c l))
    (m.get _ ((matchable r t).snd c l)) (m.split c d l) :)

omit [IntervalOperations] in
lemma turned : WeakEq k.turned :=
  (SplitDiagram.weakEq_transposeOpp' k.left).mpr k.left_we

variable
    (ok : ∀ {x} d l, (kernelPair k.T.diagonal x).Biuniversal (m.get (x := x) d l))
    (s : IsLocal F) (ready : t.CofibrantPresentation) (ann : MarkedSection.CompatibleWithComparison
        m e)

lemma compatible_of_fiberComparison {J : Type} [SmallCategory J] [HasProjections J]
    {A B C T N : SplitDiagram J DG.DGCat}
    {z : RepLift.Marking A} {a : ObjectMap A B.opp} {b : ObjectMap A C}
    {g : B.opp ⟶ T} {f : C ⟶ T} (S : IsoFamily z a b g f)
    (i : B.opp ⟶ N) (j : C ⟶ N)
    (x : J) {M} (w : Geometry.Skein.Cylinder.Boundary h M)
    (u : N.obj x ⟶ reverseCat F w)
    (q : B.obj x ⟶ edgeCat F w)
    (v : DGCat.rotate (i.app x) ≫ DGCat.opp.map u = q ≫ CupSystem.reflectFun r w)
    (L : FiberComparison (TotalKernel.diag.obj (T.obj x)) (f.app x) (DGCat.rotate (g.app x))
      (j.app x ≫ u) q b.obj a.obj (cupActions F w))
    (lit : ∀ d l, IsCupClass e (L.compare d (S.component d l))) :
    S.Compatible i j x (M = Geometry.Manifold.Collars.planeDisk) := by
  intro d d' l l' k₀ k₁ r₀ r₁ align allow
  exact (L.compatible u rfl v (d := d) (d' := d') (c := e)
    (S.iso d l) (S.iso d' l')
    (by rw [IsoFamily.iso_val]; apply lit) (by rw [IsoFamily.iso_val]; apply lit)
    r₀ r₁ align allow :)

include s ready ann

lemma compatible_on_generators {P} (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    (comparisonFamily m ok).Compatible (t.i (mirrorIso Y r)) t.main
      (Geometry.Skein.MirrorComparison.singleton a) (Y a.i =
        Geometry.Manifold.Collars.planeDisk) := by
  obtain ⟨L, hl⟩ := exists_fiberComparison a s ready k.right_we turned ann
  exact compatible_of_fiberComparison (B := reversedDiagram t.B) (e := e)
    (comparisonFamily m ok) _ _ _ (reverseEdge a) (evaluateSingleton a F P.point)
    (CupDuality.secondProjection a t) (dualComparison_negativeMap a t P.point r) L (fun d l => (hl d l).1)

lemma comparison_coherent :
    Geometry.Skein.DiskDescent.AgreesOnDisks (k.envelopingDiagram ((comparisonFamily m ok).link
          (agrees ready))) where
  concord a := IsoFamily.compatible_id _ _ (compatible_on_generators m ok s ready ann a)
  current a := IsoFamily.compatible_all _ _ (compatible_on_generators m ok s ready ann a)

lemma comparison_preservesMark :
    EvaluatesMarks m _ (comparison_coherent m ok s ready ann) := by
  intro P a d l
  exact ⟨⟨(comparisonFamily m ok).iso (x := Geometry.Skein.MirrorComparison.singleton a) d l,
        (comparisonFamily m ok).holds (x := Geometry.Skein.MirrorComparison.singleton a) d l⟩,
    heq_of_eq ((comparisonFamily m ok).iso_val (x := Geometry.Skein.MirrorComparison.singleton a) d l).symm⟩

end CategoryTheory.DG.CupDuality

namespace Geometry.Skein.MirrorComparison
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.CupDuality EnhancedSewing PhasedTangle
  SpatialAlgebra Cylinder

attribute [local instance] DGCat.relativeDK

theorem markingCriterion {I : Type} {h} {Y : I → Manifold.Collars.OrientedManifold 2}
    [CylinderReparam.IntervalOperations]
    {F : GlobalDiagram h} {r : Mirror F} {t : ComparisonSpan (framedDiagram Y F)}
    (sf : IsLocal F) (ready : t.CofibrantPresentation) (e : CupCap.CupSystem r) :
    MarkingCriterion e t where
  birepresentable_total _ _ sh a :=
    birepresentableDiagram sf ready t.forgetMap_we
      (show WeakEq t.reversedDiagramForgetMap from fun x =>
        t.forgetMap_we ((CupDescent.reflectBoundaries h Y .spaced).obj x))
      sh a
  read k m sh a := ⟨_, _, comparison_preservesMark m
    (fun {x} => biuniversal sf ready k.right_we turned sh a x) sf ready a⟩

end Geometry.Skein.MirrorComparison

end

end OAI

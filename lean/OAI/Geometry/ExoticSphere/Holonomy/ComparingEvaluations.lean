import OAI.Geometry.ExoticSphere.Holonomy.DiskModelMaps
import OAI.Geometry.ExoticSphere.Holonomy.ExtendingJetMaps

/-!
Marked maps on extended atlases transfer degree-zero classes and determine the comparison on disk
matrices.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  Skein.EnhancedSewing
open OAI.CategoryTheory.DG.GradedTruncation
open OAI.RepresentationTheory.Graded OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.CategoryTheory.DG.Truncation.ZeroCohomology
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

theorem admissibleDegrees_positive {A : DGCat} (h : admissibleDegrees.CohomologicallySupported A) :
    QuadrantSupported A :=
  fun _ _ _ _ gx e => by
    by_contra n
    have t := h _ _ gx n
    exact e ⟨t.1, t.2.1⟩

theorem positive_blip (A : DGCat) : QuadrantSupported (Truncation.zeroCohomology.obj A) :=
  admissibleDegrees_positive ((point_zeroCohomology A).cohomologicallySupported.mono
      (fun _ e => e.symm ▸ admissibleDegrees.zero))

theorem seed_neat {A : DGCat} (h : lexNonnegative.Supported A) (p : QuadrantSupported A) :
    ZeroQuantumEquiv (Truncation.ZeroCohomology.inclusion h) := by
  refine ⟨positive_blip A, p, fun i j d gd => ⟨?_, ?_⟩, fun i => ⟨i, .refl _ _⟩⟩
  · intro u v e
    have k :
        mapH ((Truncation.ZeroCohomology.inclusion h).map i j) u.val =
          mapH ((Truncation.ZeroCohomology.inclusion h).map i j) v.val :=
      congrArg Subtype.val e
    have m := congrArg (onClasses A) k
    rw [onClasses_inclusion, onClasses_inclusion] at m
    exact Subtype.ext m
  · rintro ⟨x, gx⟩
    by_cases z : x = 0
    · subst x
      exact ⟨⟨0, Morita.Homogeneous.zero⟩, Subtype.ext (map_zero (chainMap _))⟩
    have a := (h.cohomologicallySupported i j gx z).2 gd
    have b := not_imp_comm.mp (p i j d x gx) z
    have g : d = 0 := by
      have c := b.1
      change d.2 = 0 at gd
      unfold totalDegree at a
      exact Prod.ext (show d.1 = 0 by omega) gd
    subst d
    exact ⟨⟨onClasses A x, onClasses_gr _⟩, Subtype.ext (inclusion_onClasses h gx)⟩

variable {I J : Type} [SmallCategory J] [HasProjections J] {r : I → J}
  {X : MarkedDiagram r}

theorem generatedPointwise_thimble (h : Truncation.LowerSupported X.base)
    (p : ∀ x, QuadrantSupported (X.base.obj x)) :
    GeneratedPointwise (markedComparison (X := X) h) := by
  obtain ⟨c⟩ := ErasureComparison.nonempty_erasureSquare h
  rw [ErasureComparison.factor_through_left c, ErasureComparison.comparison_eq_east c h]
  refine .comp (.back _) (.comp (.comp (.we ?_) (.comp (.arrow ?_) (.back _))) (.we c.ww))
  · exact Truncation.ZeroCohomologyDiagram.we c.we
      (fun x => (c.concentratedHoms x).cohomologicallySupported)
  · intro x
    exact seed_neat (c.concentratedHoms x)
      ((quadrant.supported_sends (c.we x)).mp
        ((quadrant.supported_sends (c.ww x)).mpr (p x)))

theorem generatedPointwise_send {Y : MarkedDiagram r} (k : ComparisonCospan X Y)
    (w : WeakEq k.left) :
    GeneratedPointwise k.send := by
  have := k.right_we.isIso
  have e : inv (ho k.right) = k.right_we.isoHo.inv := by
    rw [← cancel_mono (ho k.right), IsIso.inv_hom_id, ← k.right_we.isoHo_hom, Iso.inv_hom_id]
  rw [ComparisonCospan.send, e]
  exact .comp (.we w) (.back k.right_we)

namespace DiskModelComparison

variable {h : PhaseMode} {X : MarkedDiagram (diskWordContext h)} (S : DiskModelComparison X)

theorem evenly_liftAlongPaths : GeneratedPointwise S.liftAlongPaths :=
  .comp (.back _) (generatedPointwise_thimble S.lowerSupported (fun x => admissibleDegrees_positive
        (S.obj_in_essentialImage x)))

theorem evenly_comparisonMap (w : WeakEq (diskCospan h).left) :
    GeneratedPointwise S.comparisonMap :=
  .comp (generatedPointwise_send _ w) S.evenly_liftAlongPaths

end DiskModelComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  Skein.EnhancedSewing Function PlacementComparison
open OAI.CategoryTheory.DG.GradedTruncation
open OAI.RepresentationTheory.Graded OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 50000

private theorem degree_eq_zero {C : Cochain} {u : Morita.Cohomology C} {d : Degree}
    (g : Morita.Homogeneous d u) (ne : u ≠ 0) (t : Morita.Homogeneous 0 u) : d = 0 := by
  by_contra h
  exact ne ((C.coh.cx.mem_component.mp g).symm.trans (C.coh.cx.proj_eq_zero_of_ne h t))

private theorem positive {A : DGCat}
    (e : ∀ i j (u : Morita.Cohomology (A.homComplex i j)), Morita.Homogeneous 0 u) :
    QuadrantSupported A := by
  intro i j d u gu k
  by_contra ne
  exact k ((degree_eq_zero gu ne (e _ _ u)).symm ▸ quadrant.zero)

private theorem fit {C D : Cochain} {f : Morita.CohomologyMap C D}
    (h : ∀ d : Degree, d.2 = 0 → Bijective (mapDegree d f))
    (c : ∀ u : Morita.Cohomology C, Morita.Homogeneous 0 u)
    (e : ∀ (u : Morita.Cohomology D) (d : Degree), Morita.Homogeneous d u → ¬ quadrant.mem d → u =
        0) :
    DegreeZeroComparison f := by
  constructor
  · refine ⟨fun _ g => f.map_degree g, fun u gu v gv z => ?_, fun v gv => ?_⟩
    · have k := (h _ (show (0 : Degree).2 = 0 from rfl)).1
          (a₁ := ⟨u, gu⟩) (a₂ := ⟨v, gv⟩) (Subtype.ext z)
      exact congrArg Subtype.val k
    · obtain ⟨u, eu⟩ := (h 0 rfl).2 ⟨v, gv⟩
      exact ⟨u.val, u.property, congrArg Subtype.val eu⟩
  · intro v d gv n
    have m := not_imp_comm.mp (e v d gv) n
    refine ⟨m.1, m.2, fun hd => ?_⟩
    obtain ⟨u, k⟩ := (h d hd).2 ⟨v, gv⟩
    have t : Morita.Homogeneous 0 v :=
      (show f u.val = v from congrArg Subtype.val k) ▸ f.map_degree (c u.val)
    exact congrArg Prod.fst (degree_eq_zero gv n t)

theorem fits {I J : Type} [SmallCategory J] [HasProjections J] {r : I → J}
    {X Y : MarkedDiagram r} {a : DerivedHom X Y} (e : GeneratedPointwise a)
    {x : J} (px : ∀ i j (u : Morita.Cohomology ((X.base.obj x).homComplex i j)),
        Morita.Homogeneous 0 u)
    (p q : MarkedDiagram.Spot r x) :
    DegreeZeroComparison (MarkedDiagram.call r p q a) :=
  fit (generatedPointwise_mapDegree e p q) (px _ _) (fun _ _ =>
    ((generatedPointwise_positive e x).mp (positive px)) _ _ _ _)

theorem local_pull
    {J K L : Type} [SmallCategory J] [SmallCategory K] [SmallCategory L]
    [HasProjections J] [HasProjections K] [HasProjections L]
    {I : Type} (r : I → J)
    {f : J ⥤ K} {g : K ⥤ L} (p : PreservesCuts f) (q : PreservesCuts g)
    {X Y : MarkedDiagram (g.obj ∘ f.obj ∘ r)}
    (a : DerivedHom X Y) :
    (MarkedDiagram.derives_pull r p).map ((MarkedDiagram.derives_pull _ q).map a) ≍
      (MarkedDiagram.derives_pull r (p.comp q)).map a :=
  heq_of_eq (HoAction.same
    ((MarkedDiagram.derives_pull _ q).hoAction.trans (MarkedDiagram.derives_pull r p).hoAction)
    (MarkedDiagram.derives_pull r (p.comp q)).hoAction
    (by intros; simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho]; rfl)
    a)

variable {h : PhaseMode} {A : Atlas} {B X : Marked h}

section
variable {J K L : Type} [SmallCategory J] [SmallCategory K] [SmallCategory L]
    [HasProjections J] [HasProjections K] [HasProjections L] {I : Type}

private abbrev restrictedMap (r : I → J) {w : J ⥤ SurfaceContexts} (s : PreservesCuts w)
    (X Y : MarkedDiagram (w.obj ∘ r)) :=
  DerivedHom ((MarkedDiagram.pull r s).obj X) ((MarkedDiagram.pull r s).obj Y)

private abbrev restrictComparison (r : I → J) {f : J ⥤ K} (p : PreservesCuts f)
    {w : K ⥤ SurfaceContexts} (s : PreservesCuts w) (X Y : MarkedDiagram (w.obj ∘ f.obj ∘ r)) :
    restrictedMap (f.obj ∘ r) s X Y → restrictedMap r (p.comp s) X Y :=
  (MarkedDiagram.derives_pull r p).map

private theorem restrictComparison_comp (r : I → J)
    {f : J ⥤ K} {g : K ⥤ L} {w : L ⥤ SurfaceContexts}
    (p : PreservesCuts f) (q : PreservesCuts g) (s : PreservesCuts w)
    (X Y : MarkedDiagram (w.obj ∘ g.obj ∘ f.obj ∘ r))
    (a : restrictedMap (g.obj ∘ f.obj ∘ r) s X Y) :
    restrictComparison r p (q.comp s) X Y (restrictComparison (f.obj ∘ r) q s X Y a) =
      restrictComparison r (p.comp q) s X Y a :=
  eq_of_heq (local_pull r p q a :)

end

set_option maxHeartbeats 200000 in
theorem byIncludeDisk_byRestrictAtlas (s : A.Decomposable) {I : Type} (r : I → A.Label)
    (k : (A.pull r).Key) (a : DerivedHom (localWide s (r ∘ k) B) (localWide s (r ∘ k) X)) :
    byIncludeDisk (A := A.pull r) (fun _ => s _) k (byRestrictAtlas s r k a) =
      byIncludeDisk s (r ∘ k) a :=
  (restrictComparison_comp (diskWordContext h) (includeDisk (A.pull r) k) (restrictAtlas A r)
      (atlasInclusion s.withDisk) B X a :)

abbrev ExtendsOnAtlases (X : Marked h) :=
  ∀ {A : Atlas} (s : A.Decomposable), ExtendedFromDisk A
    (restrictToAtlas s.withDisk X.base).activeCat

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

theorem byIncludeDisk_bijective (b : ExtendsOnAtlases B) (w : ExtendsOnAtlases X)
    (s : A.Decomposable) (k : A.Key) :
    Bijective (byIncludeDisk (B := B) (X := X) s k) :=
  bijective_pull_map _ k (b s) (w s).prism_local

set_option maxHeartbeats 200000 in
theorem generatedPointwise_byIncludeDisk (b : ExtendsOnAtlases B) (w : ExtendsOnAtlases X)
    (s : A.Decomposable) (k : A.Key)
    {a : DerivedHom (localWide s k B) (localWide s k X)}
    (e : GeneratedPointwise (byIncludeDisk s k a)) : GeneratedPointwise a :=
  generatedPointwise_includeDisk _ k (b s) (w s) e

theorem almanac_exists
    (b : ExtendsOnAtlases B) (w : ExtendsOnAtlases X)
      (p : ∀ x i j (u : Morita.Cohomology ((B.base.obj x).homComplex i j)), Morita.Homogeneous 0 u)
    {blue : DerivedHom (localDisk B) (localDisk X)}
    (o : RespectsSplits blue) (e : GeneratedPointwise blue) :
    ∃ m : MarkedComparison B X, m.diskMap = blue := by
  let rose {A : Atlas} (s : A.Decomposable) (k : A.Key) :=
    ((byIncludeDisk_bijective b w s k).2 blue).choose
  have d {A : Atlas} (s : A.Decomposable) (k : A.Key) :
      byIncludeDisk s k (rose s k) = blue :=
    ((byIncludeDisk_bijective b w s k).2 blue).choose_spec
  refine ⟨{ diskMap := blue, atlasMap := @rose, includeDisk := @d
            restrictAtlas := ?_, append := fun _ _ => o.preserves_joins (DiskWords.partition _ _)
            vacuum := ?_, degreeZeroComparison := ?_}, rfl⟩
  · intro A s I r k
    apply (byIncludeDisk_bijective b w _ _).1
    rw [byIncludeDisk_byRestrictAtlas, d, d]
  · rw [MarkedDiagram.vacant_emptyMark _ (diskWordContext_nil _)]
    exact o.preserves_empty
  · intro A s k i g t
    have j : GeneratedPointwise (rose s k) :=
      generatedPointwise_byIncludeDisk b w s k ((d s k).symm ▸ e)
    exact fits j (p _) _ _

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.SpatialAlgebra OAI.CategoryTheory.GroupoidCoefficients
  Skein.EnhancedSewing PlacementComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

class FrameCollapseInvariant : Prop where
  invariant (h : PhaseMode) : InvariantUnderEquivalence (frameGroupSplitting h)

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]

theorem diskLocal_of_extendedFromDisk {X : SplitDiagram SurfaceContexts DGCat}
    (w : ExtendedFromDisk diskAtlas (restrictToAtlas diskAtlas_decomposable.withDisk X).activeCat) :
    (contextEnvironment diskAtlas).IsLocal (restrictToAtlas diskAtlas_decomposable X).activeCat :=
  w.prism_local.res (includeDisk_commutes diskAtlas diskAtlas.base)

variable [IntegratesModels] [FrameCollapseInvariant]

theorem frameSlots_here (h : PhaseMode) :
    (contextEnvironment diskAtlas).IsLocal (frameSlots diskAtlas h).activeCat := by
  have := frameCospan_iso h (FrameCollapseInvariant.invariant h)
  apply ((contextEnvironment diskAtlas).isLocal_iso_iff
    (SplitDiagram.derivedForget (frameCospan diskAtlas_decomposable h).send)).mp
  exact diskLocal_of_extendedFromDisk (IntegratesModels.wide_framePaths diskAtlas_decomposable _)

namespace HolonomyComparison

variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

/-- The parity comparison at a disk. -/
def diskModelComparison (J : DiskModelDisplay P) (h) :
    DiskModelComparison (localDisk (markedCylinderDiagram P h)) where
  segal := (y_segal P h).pull (atlasInclusion diskAtlas_decomposable)
  localCondition := y_here P h _
  hereFrameSlots := frameSlots_here h
  disk_in_image := fun i j _ _ => J.motionInvariant h i j _ _
  splitsLabels := fun _ => Prod.ext (PlacedLabels.image_drop _) (PlacedLabels.image_drop _)
  labeling := J.labelRule h
  clear := J.bijectiveOnHoms h
  label_key := J.label_root

def frameMap (J : DiskModelDisplay P) (h) :
    DerivedHom (localDisk (standardDiskLabels h).band) (localDisk (markedCylinderDiagram P h)) :=
  (diskModelComparison J h).comparisonMap

variable [AdmitsExtension DGCat]

theorem exists_comparison_model (J : DiskModelDisplay P) (w : ExtendsBoth P) (h) :
    ∃ m : MarkedComparison (standardDiskLabels h).band (markedCylinderDiagram P h), m.diskMap =
      frameMap J h :=
  almanac_exists (B := (standardDiskLabels h).band) (X := markedCylinderDiagram P h)
    (blue := frameMap J h)
    (fun s => IntegratesModels.wide_framePaths s h)
    (fun s => w s h)
    (fun x i j u => MatrixEvaluation.pure (X := SurfaceContexts.pathGroupoids.presentedGroupoid x)
        (x := i) (y := j) h u)
    (diskModelComparison J h).comparisonMap_respectsSplits
    ((diskModelComparison J h).evenly_comparisonMap (frameCospan_we h
          (FrameCollapseInvariant.invariant h)))

end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.SpatialAlgebra Skein.EnhancedSewing OAI.RepresentationTheory.Graded
  OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded.EntryTest
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

section
variable {J : Type} [SmallCategory J] [HasProjections J]
    {x : J} {G : Type} [Group G] {O : CoordinateRing G}
    {L : SlotSystem J}

variable (P : MatrixLabels L O) {X : SplitDiagram J DGCat}

def matrixEntry {A : DGCat} (f : Truncation.zeroCohomology.obj A ⟶ P.scalarCategory x)
    {s t : A.Obj} (g : Morita.Cohomology (A.homComplex s t))
    (j : P.idx (f.obj t)) (i : P.idx (f.obj s)) : ℂ :=
  P.matrix (chainMap (f.map _ _) (Truncation.ZeroCohomology.projectionH A g)) j i

lemma matrixEntry_on {A : DGCat} (f : Truncation.zeroCohomology.obj A ⟶ P.scalarCategory x)
    {s t : A.Obj} (g : Morita.Cohomology (A.homComplex s t))
    {a b} (e : f.obj s = a) (d : f.obj t = b)
    (j : P.idx (f.obj t)) (i : P.idx (f.obj s)) :
    P.matrix (chainMap (DGCat.on f e d) (Truncation.ZeroCohomology.projectionH A g))
      (P.transportIndex d j) (P.transportIndex e i) = matrixEntry P f g j i := by
  subst a b; rfl

lemma matrixEntry_hub {A : DGCat} {f g : Truncation.zeroCohomology.obj A ⟶ P.scalarCategory x}
    (e : ∀ s, f.obj s = g.obj s)
    (d : ∀ {s t : A.Obj} (u : Morita.Cohomology (A.homComplex s t)) j i,
        matrixEntry P f u j i = matrixEntry P g u (P.transportIndex (e t) j) (P.transportIndex (e s) i)) :
    f = g := by
  refine DGCat.hom_ext e ?_
  intro s t
  refine CochainMap.eq_of_apply_eq fun v => ?_
  obtain ⟨u, rfl⟩ := Truncation.ZeroCohomology.projectionH_surj (A := A) v
  refine P.matrix_inj (Matrix.ext fun j i => ?_)
  obtain ⟨j, rfl⟩ := (P.transportIndex (e t)).surjective j
  obtain ⟨i, rfl⟩ := (P.transportIndex (e s)).surjective i
  exact (matrixEntry_on P f u _ _ j i).trans (d u j i)

lemma matrixEntry_ext (h : Disk.MatrixEntries.Collects x)
    {f g : Truncation.zeroCohomologyDiagram.obj X ⟶ P.scalarDiagram}
    (e : ∀ z a, (f.app z).obj a = (g.app z).obj a)
    (d : ∀ {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) j i,
        matrixEntry P (f.app x) u j i = matrixEntry P (g.app x) u
          (P.transportIndex (e _ t) j) (P.transportIndex (e _ s) i)) :
    f = g := by
  exact Disk.MatrixEntries.scalarDiagram_ext h e (matrixEntry_hub _ (e _) d)

lemma labeling_entry (r : P.ScalarRealization X) (h : X.Segal)
    {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) (j i) :
    matrixEntry P ((r.zeroComparison h).app x) u j i = r.read u j i :=
  congrArg (fun m => m j i) (r.zeroComparison_projection h u)

variable {L' : SlotSystem J} {O' : CoordinateRing G}
    {a : SlotSystem.Hom L L'}

lemma matrixEntry_foam (Q : MatrixLabels L' O') (π : MatrixLabels.Hom a P Q)
    {B : DGCat} (f : Truncation.zeroCohomology.obj B ⟶ P.scalarCategory x)
    {s t : B.Obj} (u : Morita.Cohomology (B.homComplex s t)) (j i) :
    matrixEntry Q (f ≫ π.scalarDiagram.app x) u (π.idx _ j) (π.idx _ i) =
      matrixEntry P f u j i :=
  π.scalarDiagram_entry (chainMap (f.map _ _) (Truncation.ZeroCohomology.projectionH B u)) i j

lemma labeling_natural (h : Disk.MatrixEntries.Collects x)
    (Q : MatrixLabels L' O') (π : MatrixLabels.Hom a P Q)
    {Y : SplitDiagram J DGCat} (r : P.ScalarRealization X) (s : Q.ScalarRealization Y)
    (b : X.Segal) (c : Y.Segal)
    (u : X ⟶ Y)
    (e : ∀ z w, π.app z (r.label w) = s.label ((u.app z).obj w))
    (d : ∀ {w v : (X.obj x).Obj} (g : Morita.Cohomology ((X.obj x).homComplex w v))
        (i : P.idx (r.label w)) (j : P.idx (r.label v)),
      s.read (mapH ((u.app x).map _ _) g)
        (Q.transportIndex (e x v) (π.idx _ j)) (Q.transportIndex (e x w) (π.idx _ i)) =
      r.read g j i) :
    r.zeroComparison b ≫ π.scalarDiagram = Truncation.zeroCohomologyDiagram.map u ≫
      s.zeroComparison c := by
  refine matrixEntry_ext Q h e ?_
  intro w v g j i
  obtain ⟨j, rfl⟩ := (π.idx (r.label v)).surjective j
  obtain ⟨i, rfl⟩ := (π.idx (r.label w)).surjective i
  refine (matrixEntry_foam P Q π ((r.zeroComparison b).app _) g j i).trans
    ((labeling_entry P r _ _ _ _).trans ?_)
  refine (d g i j).symm.trans ?_
  exact (labeling_entry Q s c _ _ _).symm

end

open OAI.CategoryTheory.GroupoidCoefficients DiskComparison

namespace HolonomyComparison
variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

def labeling (J : DiskModelDisplay P) (h : PhaseMode) :
    Truncation.zeroCohomologyDiagram.obj (restrictToAtlas diskAtlas_decomposable
        (diskGeneratedDiagram P h)) ⟶ frameSlots diskAtlas h :=
  (J.labelRule h).zeroComparison ((y_segal P h).pull (atlasInclusion diskAtlas_decomposable))

lemma labeling_forgetPhaseSlots (J : DiskModelDisplay P) :
    labeling J .lifted ≫ forgetPhaseSlots diskAtlas .lifted =
      Truncation.zeroCohomologyDiagram.map ((atlasRestriction diskAtlas_decomposable).map
          (eraseLabels P)) ≫ labeling J .bare :=
  labeling_natural _ Disk.MatrixEntries.Interval.collects_diskPoint _
    (LabelledWord.wordRepresentationsErase _ _)
    (J.labelRule _) (J.labelRule _) ((y_segal P .lifted).pull (atlasInclusion diskAtlas_decomposable))
    ((y_segal P .bare).pull (atlasInclusion diskAtlas_decomposable))
    ((atlasRestriction diskAtlas_decomposable).map (eraseLabels P)) (fun _ => J.erased_key)
    (fun g i j => J.erased g i j)

abbrev reflectedLabels (J : DiskModelDisplay P) :=
  J.frame.scalarRealization.zeroComparison J.frame.segal

lemma labeling_reflectedLabels (J : DiskModelDisplay P) :
    (labeling J .lifted).app Holonomy.diskContext =
      (reflectedLabels J).app ((includeDirect diskReflections).obj Holonomy.diskContext) := by
  refine matrixEntry_hub (Holonomy.diskPalette .lifted) (A :=
      (restrictToAtlas diskAtlas_decomposable (diskGeneratedDiagram P .lifted)).obj Holonomy.diskContext)
    (x := Holonomy.diskContext) (fun a => J.same_key (x := Holonomy.diskContext) a) ?_
  intro s t u j i
  refine (labeling_entry (Holonomy.diskPalette .lifted) (J.labelRule .lifted)
    ((y_segal P .lifted).pull (atlasInclusion diskAtlas_decomposable)) (x := Holonomy.diskContext) u j i).trans ?_
  refine (J.same u i j).symm.trans ?_
  exact (labeling_entry _ J.frame.scalarRealization J.frame.segal
      (x := ((includeDirect diskReflections).obj Holonomy.diskContext)) u _ _).symm

abbrev underlyingPhaseDiagram (P : DiskModels R) :=
  (includeDirect_preservesCuts diskReflections).pullObj (reflectedDiagram diskReflections diskAtlas_decomposable
      (diskGeneratedDiagram P .lifted))

def restrictedLabels (J : DiskModelDisplay P) :
    Truncation.zeroCohomologyDiagram.obj (underlyingPhaseDiagram P) ⟶
      frameSlots diskAtlas .lifted :=
  Truncation.zeroCohomologyDiagram.map (includeDirectLine diskReflections diskAtlas_decomposable
      (diskGeneratedDiagram P .lifted)) ≫ labeling J .lifted

lemma restrictedLabels_app (J : DiskModelDisplay P) (x) :
    (restrictedLabels J).app x = (labeling J .lifted).app x := by
  change Truncation.zeroCohomology.map (𝟙 ((restrictToAtlas diskAtlas_decomposable
          (diskGeneratedDiagram P .lifted)).obj x)) ≫ (labeling J .lifted).app x = _
  rw [Truncation.zeroCohomology.map_id, id_comp]

lemma restrictedLabels_eq (J : DiskModelDisplay P) (b : Truncation.zeroCohomologyDiagram.obj
      (underlyingPhaseDiagram P) ⟶ frameSlots diskAtlas .lifted)
    (e : ∀ x, b.app x = (reflectedLabels J).app ((includeDirect diskReflections).obj x)) :
    restrictedLabels J = b := by
  refine Disk.MatrixEntries.scalarDiagram_ext (P := Holonomy.diskPalette .lifted)
    Disk.MatrixEntries.Interval.collects_diskPoint ?_ ?_
  · intro z
    rw [e, restrictedLabels_app]
    exact fun s => J.same_key (x := z) s
  · exact (restrictedLabels_app ..).trans ((labeling_reflectedLabels J).trans (e _).symm)

end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

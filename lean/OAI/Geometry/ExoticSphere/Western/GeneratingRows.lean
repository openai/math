import OAI.CategoryTheory.DG.KernelCorrespondence.Basic
import OAI.Geometry.ExoticSphere.Western.MarkedComparison
import OAI.Geometry.ExoticSphere.Western.PageSpans
import OAI.Geometry.Skein.SeamAction.ReflectionData

/-!
Isomorphisms on the generating rows detect equivalences of the marked kernels under changes of base.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Compression
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.SegalKernel
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Function

variable {I I' V W : Type} {D : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {D' : CategoryTheory.BigradedDG.Morita.IndexedCategory I'}
  {e : V → ℤ} {e' : W → ℤ}
  {A : AlgebraDiagram V DGCat} {B : AlgebraDiagram W DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram B}

structure GeneratingRows (X Y : ModuleDiagram A) (v : V) (U : I → Prop) where
  LeftLabel : Type
  RightLabel : Type
  left : LeftLabel → (X.atVertex v).Obj
  right : RightLabel → (Y.atVertex v).Obj
  pairIndex : LeftLabel → RightLabel → I
  generates_left : Generates (X.atVertex v) left
  generates_right : Generates (Y.atVertex v) right
  region (i) : U i ↔ ∃ m n, i = pairIndex m n

variable {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e' X' Y'}
  {v : V} {U : I → Prop}
  {P : SegalKernel Y X} {P' : SegalKernel Y' X'}
  {M : CategoryTheory.BigradedDG.Morita.LeftModule D} {M' :
      CategoryTheory.BigradedDG.Morita.LeftModule D'}

def HasRowTests (a : KernelCorrespondence D e X Y) (p : GeneratingRows X Y v U) : Prop :=
  ∀ m n, Nonempty (a.FiberMark v (p.pairIndex m n) (p.right n, p.left m))

private lemma GeneratingRows.coverage (p : GeneratingRows X Y v U)
    {N : CategoryTheory.BigradedDG.Morita.LeftModule D} (f : DerivedHom M N)
    {R : p.RightLabel → p.LeftLabel → Prop}
    (h : ∀ n m, Bijective (DerivedHom.mapGrassmannH f (i := p.pairIndex m n) (j := ())) ↔ R n m) :
    BijectiveOnRows U f ↔ ∀ n m, R n m := by
  constructor
  · intro w n m
    exact (h n m).mp (w _ ((p.region _).mpr ⟨m, n, rfl⟩) ())
  · intro w i hi _
    obtain ⟨m, n, rfl⟩ := (p.region _).mp hi
    exact (h n m).mpr (w n m)

private lemma bij_iff {X Y Z T : Type} {f : X → Y} {g : Z → T}
    {i : Z → X} {j : T → Y}
    (a : Bijective i) (b : Bijective j)
    (e : ∀ z, f (i z) = j (g z)) :
    Bijective f ↔ Bijective g := by
  rw [← Bijective.of_comp_iff f a,
      ← Bijective.of_comp_iff' b g,
      show f ∘ i = j ∘ g from funext e]

lemma HasRowTests.bijectiveOnRows_iff_isIso {p : GeneratingRows X Y v U} (h : HasRowTests a p)
    (s : a.Corresponds M P) {N : CategoryTheory.BigradedDG.Morita.LeftModule D}
      {Q : SegalKernel Y X} (s' : a.Corresponds N Q)
    (f : DerivedHom M N) :
    BijectiveOnRows U f ↔ CategoryTheory.IsIso (mapBimodule (s.homEquiv s' f) (.one v)) := by
  rw [frame_generates _ p.generates_right p.generates_left]
  refine p.coverage _ (fun n m => ?_)
  obtain ⟨u⟩ := h m n
  exact bij_iff (s.toModuleClass_bij u) (s'.toModuleClass_bij u) (s.toModuleClass_homEquiv u s' f)

variable {j : V → W} {c : AlgebraDiagram.Map j A B}
  {f : ModuleDiagram.Map c Y Y'} {g : ModuleDiagram.Map c X X'}
  {k : I → I'} {F : CategoryTheory.BigradedDG.Morita.QuasiFunctor D D' k}
  {i : I} {i' : I'}
  {x : (X.atVertex v).Obj} {y : (Y.atVertex v).Obj}
  {x' : (X'.atVertex (j v)).Obj} {y' : (Y'.atVertex (j v)).Obj}

abbrev graphPoint (F : CategoryTheory.BigradedDG.Morita.QuasiFunctor D D' k) (e : k i = i') :
    F.bimodule.grassmannH i i' :=
  e ▸ F.grassmannMark i

/-- Calibrated pair of positions for a link. -/
abbrev CompatibleTests (l : a.BaseChange a' F.bimodule g f)
    (u : a.FiberMark v i (y, x)) (u' : a'.FiberMark (j v) i' (y', x'))
    (ei : k i = i') : Prop :=
  l.CompatibleMarks u u' (graphPoint F ei)

variable {l : a.BaseChange a' F.bimodule g f}
    {u : a.FiberMark v i (y, x)} {u' : a'.FiberMark (j v) i' (y', x')}

lemma test_image
    {ei : k i = i'} (h : CompatibleTests l u u' ei)
    (s : a.Corresponds M P) (s' : a'.Corresponds M' P')
    (d : DerivedHom M (F.bimodule ⊚ M'))
    (p : VertexClass P v y x) (q : VertexClass P' (j v) y' x') :
    DerivedHom.mapGrassmannH d (s.toModuleClass u p) = graphPoint F ei ⋈ₕ s'.toModuleClass u' q ↔
      HEq (MapOver.mapVertexClass (l.homEquiv s s' d) p) q := by
  subst i'
  have a : (f.atVertex v).obj y = y' := congrArg Prod.fst h.slot_eq
  have b : (g.atVertex v).obj x = x' := congrArg Prod.snd h.slot_eq
  subst y' x'
  rw [l.toModuleClass s s' h d, heq_iff_eq]
  exact ((F.grassmannMark_pull _ _ _).1.eq_iff).trans (s'.toModuleClass_bij _).1.eq_iff

private lemma bij_testImage
    {ei : k i = i'} (h : CompatibleTests l u u' ei)
    (s : a.Corresponds M P) (s' : a'.Corresponds M' P')
    (d : DerivedHom M (F.bimodule ⊚ M')) :
    Bijective (DerivedHom.mapGrassmannH d (i := i) (j := ())) ↔
      Bijective (MapOver.mapVertexClass (l.homEquiv s s' d) (p := v) (u := y) (w := x)) := by
  subst i'
  have a : (f.atVertex v).obj y = y' := congrArg Prod.fst h.slot_eq
  have b : (g.atVertex v).obj x = x' := congrArg Prod.snd h.slot_eq
  subst y' x'
  exact bij_iff (s.toModuleClass_bij u) ((F.grassmannMark_pull ..).comp (s'.toModuleClass_bij u'))
    (l.toModuleClass s s' h d)

def MapsTests (l : a.BaseChange a' F.bimodule g f) (p : GeneratingRows X Y v U) : Prop :=
  ∀ m n, ∃ i' y' x', ∃ (u : a.FiberMark v (p.pairIndex m n) (p.right n, p.left m))
    (u' : a'.FiberMark (j v) i' (y', x'))
    (ei : k (p.pairIndex m n) = i'), CompatibleTests l u u' ei

variable {plot : GeneratingRows X Y v U}

lemma MapsTests.bijectiveOnRows_iff_pointwiseBijective (h : MapsTests l plot)
    (s : a.Corresponds M P) (s' : a'.Corresponds M' P')
    (d : DerivedHom M (F.bimodule ⊚ M')) :
    BijectiveOnRows U d ↔ PointwiseBijective v (l.homEquiv s s' d) := by
  rw [pointwiseBijective_generates _ plot.generates_right plot.generates_left]
  refine plot.coverage d (fun n m => ?_)
  obtain ⟨_, _, _, _, _, _, p⟩ := h m n
  exact bij_testImage p s s' d

/-- Identifies a weight at a pointed whole with a kernel on the linear side and an entry in the
kernel. -/
def RepresentsPoint (u : a.FiberMark v i (y, x))
    (p : VertexClass P v y x) (m : KernelClass (atObject D i) atObjectUnit) :=
  ∃ (M : CategoryTheory.BigradedDG.Morita.LeftModule D) (s : a.Corresponds M P),
    RepresentsClass M (s.toModuleClass u p) m

lemma MapsTests.isoOnRows_iff (h : MapsTests l plot)
    {ei : k i = i'} (mid : CompatibleTests l u u' ei)
    {p : VertexClass P v y x} {q : VertexClass P' (j v) y' x'} {m n}
    (a : RepresentsPoint u p m) (b : RepresentsPoint u' q n) :
    IsoOnRows U m ((PointedFunctor.of (atObject D i) (atObject D' i') F ei).kernel ≫ᶜ n) ↔
      PreservesPoint v f g p q := by
  obtain ⟨M, s, r⟩ := a
  obtain ⟨M', s', r'⟩ := b
  rw [RepresentsClass.isoOnRows_iff r ((RepresentsClass.reindex_graph F ei).comp r')]
  constructor
  · rintro ⟨d, t, w⟩
    exact ⟨congrArg Prod.fst mid.slot_eq, congrArg Prod.snd mid.slot_eq, _,
      (h.bijectiveOnRows_iff_pointwiseBijective s s' d).mp w, (test_image mid s s' d p q).mp t⟩
  · rintro ⟨_, _, c, w, t⟩
    obtain ⟨d, rfl⟩ := (l.homEquiv s s').surjective c
    exact ⟨d, (test_image mid s s' d p q).mpr t,
        (h.bijectiveOnRows_iff_pointwiseBijective s s' d).mpr w⟩

open OAI.CategoryTheory.BigradedDG

private lemma degree_zero {X Y : Cochain} {n : ℤ} (f : ShiftedHomologyMap X Y n)
    (e : n = 0) {x : GrassmannH X} (h : IsPure 0 x) :
    IsPure 0 (f.grassmann x) := by
  rw [← h.rest]
  have a := f.gr h.1
  subst n
  rw [show ((0, 0) : Algebra.BigradedComplex.Degree) = 0 from rfl, sub_zero] at a
  rw [GrassmannH.pure, ShiftedHomologyMap.grassmann_monomial]
  exact pure_spec a

lemma exists_representative (u : a.FiberMark v i (y, x))
    (no : e v = 0)
    {p : VertexClass P v y x} (h : IsPure 0 p) :
    ∃ m, RepresentsPoint u p m := by
  obtain ⟨m, r⟩ := RepresentsClass.exists_of (M := a.moduleOfKernel P) (i := i) (j := ())
    (degree_zero ((a.moduleOfKernelIso P).alpha u) no h)
  exact ⟨m, _, a.moduleOfKernelIso P, r⟩

end Western.Compression

namespace Western.Compression
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.MarkedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG.ShiftedBarComparison

abbrev hullCorner (A : MarkedBoundary) (a : A.Label) := atObject A.dg (A.modelObj a)

abbrev rawCorner (A : MarkedBoundary) (a : A.Label) := atObject A.rightCat (A.rightObj a)

def RepresentsEquiv (A : MarkedBoundary) (a : A.Label) (i : PointedFunctor (rawCorner A a)
      (hullCorner A a)) :
    Prop :=
    RepresentsAt a A.equiv.hom i.kernel ∧ RepresentsAt a A.equiv.inv i.rightAdjoint

variable {A B : MarkedBoundary} {S : ShiftedBarComparison.PairRegion A B}
  {P : CategoryTheory.BigradedDG.Morita.Bimodule B.dg A.dg}
    {M : CategoryTheory.BigradedDG.Morita.LeftModule S.cat}

private lemma positive_representative {a : A.Label}
    {i : PointedFunctor (rawCorner A a) (hullCorner A a)} (h : RepresentsEquiv A a i) :
    RepresentsAt () (A.rightComparison (fun _ => a)) i.kernel := h.1

private lemma negative_representative {a : A.Label}
    {i : PointedFunctor (rawCorner A a) (hullCorner A a)} (h : RepresentsEquiv A a i) :
    RepresentsAt () (A.leftComparison (fun _ => a))
      ((A.duality.pointed (A.leftObj a)).kernel ≫ᶜ i.rightAdjoint.transpose) := by
  refine RepresentsAt.comp ?_ (RepresentsAt.turn ?_)
  · exact RepresentsClass.graph ..
  · exact h.2

private lemma paired_representative
    {X Y : PointedDGCat Unit} {L : MarkedBimodule (X.tensor Y) PointedDGCat.unitCat}
    {p : KernelClass ((markedCorner X ()).tensor (markedCorner Y ())) atObjectUnit}
    (h : RepresentsAt () L p) :
    RepresentsAt () L.split p.split :=
  RepresentsClass.split h

lemma represents_evaluation {n : ℤ} (t : FiberComparison S n P M) (no : n = 0)
    {a : A.Label} {b : B.Label}
    {i : PointedFunctor (rawCorner A a) (hullCorner A a)}
    {j : PointedFunctor (rawCorner B b) (hullCorner B b)}
    (h : RepresentsEquiv A a i) (k : RepresentsEquiv B b j)
    {x : P.grassmannH (B.modelObj b) (A.modelObj a)}
    {p : KernelClass (hullCorner B b) (hullCorner A a)}
    (hp : RepresentsClass P x p)
    {r : S.PairObj} (e : S.meet a b = r)
    {y : M.grassmannH r ()} {m : KernelClass (atObject S.cat r) atObjectUnit}
    (hm : RepresentsClass M y m)
    (xy : HEq (t.grassmann a b x) y) :
    ((PointedFunctor.of ((atObject A.leftCat (A.leftObj a)).tensor (rawCorner B b))
          (atObject S.cat r) S.jointFunctor e).kernel ≫ᶜ m).split =
      (A.duality.pointed (A.leftObj a)).kernel ≫ᶜ (j.kernel ≫ᶜ p ≫ᶜ i.rightAdjoint).transpose := by
  subst n r
  rw [← eq_of_heq xy] at hm
  have read := (t.comparison (S := Unit) (fun _ => a) (fun _ => b) (fun _ => x)).derivedIso
  rw [← pairBimodule_eq] at read
  erw [KernelClass.transpose_compose, KernelClass.transpose_compose, KernelClass.assoc,
      ←KernelClass.assoc (A.duality.pointed _).kernel]
  refine RepresentsAt.via_eq (s := ()) ?_
    ((negative_representative h).comp ((RepresentsAt.turn ?_).comp ((positive_representative k).turn)))
    ((shiftQ_zero _).symm.trans read)
  · refine paired_representative (RepresentsAt.comp ?_ ?_)
    · exact RepresentsClass.graph ..
    · exact hm
  · exact hp

end Western.Compression

namespace Western.Compression
open OAI.CategoryTheory.DG Skein.SeamAction Skein.EnhancedSewing Decomposition Skein.Collar
  Skein.SpatialAlgebra OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap
  OAI.CategoryTheory.DG.MarkedBimodule
open _root_.CategoryTheory hiding Arrow

variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'}
    {S : Cutting P Q} {S' : Cutting P' Q'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (l : ReflectionData m E)

lemma insertion (R : PhasedCategories) (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (q : UnaryOp (nil .lifted M) (nil .lifted N))
    (e : q.embedding = p)
    (u : q.obj emptyTangle = emptyTangle) :
    pushforward R .lifted M N p =
      PointedFunctor.of _ _ (R.one q) u := by
  have r : q = R.emptyBoundaryOps.one .lifted M N p := by
    apply Skein.PhasedTangle.phasedUnary_span _ emptyTangle
      (u.trans (R.emptyBoundaryOps.unary_empty ..).symm)
    rw [(R.emptyBoundaryOps.unary_supported ..).1]
    exact congrArg _ e
  subst q
  rfl

abbrev emptyPlacement (F : PieceEmbedding k P P') :=
  (F.route true (PushesMarking.zero (h := .lifted) k)).unaryExpression.uno

variable (E) in
include E in
lemma vacuum_fixed (w : CutEmbedding k S S') :
    (w.route .lifted).unaryExpression.uno.obj emptyTangle = emptyTangle :=
  congrArg MarkedObject.wire (w.move_vacuum E)

variable (E)

lemma spanAction_eq (R : PhasedCategories) (w : CutEmbedding k S S') :
    spanAction R w = PointedFunctor.of _ _ (w.inducedGluingMap R .lifted) (vacuum_fixed E w) :=
  insertion _ _ _ _ _ ((UnaryEmbedding.unaryExpression_uno_e _).trans rfl) _

include E in
lemma through_preservesVacuum (F : PieceEmbedding k P P') :
    (emptyPlacement F).obj emptyTangle = emptyTangle :=
  congrArg MarkedObject.wire (F.mapLabel_vacuum E)

lemma pagePushforward_eq (R : PhasedCategories) (F : PieceEmbedding k P P') :
    pagePushforward R F = PointedFunctor.of _ _ (R.one (emptyPlacement F))
      (through_preservesVacuum E F) :=
  insertion _ _ _ _ _ ((UnaryEmbedding.unaryExpression_uno_e _).trans rfl) _

abbrev pageCategory (P : BoundaryPiece Y) :=
  atObject (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (P.pieceCategory E 0))
    (P.vacuum E).label

abbrev pageEmbeddingFunctor (F : PieceEmbedding k P P') :=
  F.mapCategory (PushesMarking.zero k) E

lemma pageEmbeddingFunctor_preservesVacuum (F : PieceEmbedding k P P') :
    (pageEmbeddingFunctor E F).obj (P.vacuum E).label = (P'.vacuum E).label :=
  congrArg MarkedObject.label (F.mapLabel_vacuum E)

abbrev path (F : PieceEmbedding k P P') :=
  PointedFunctor.strict (pageCategory E P) (pageCategory E P') (pageEmbeddingFunctor E F)
    (pageEmbeddingFunctor_preservesVacuum E F)

variable {E}

def pageEquiv (l : ReflectionData m E) (P : BoundaryPiece Y) :
    PointedFunctor (positiveCategory m.diskAction P) (pageCategory E P) :=
  pointedEquiv (P.vacuum E) (l.modelComparison.comparisonArc (P.east 0))

lemma iso_pageEquiv (P : BoundaryPiece Y) : (pageEquiv l P).IsEquivalence :=
  iso_pointedEquiv ..

lemma representsEquiv (P : BoundaryPiece Y) :
    RepresentsEquiv (l.comparisonFamily P 0) (P.vacuum E) (pageEquiv l P) :=
  ⟨representsAt_pointedEquiv _ (l.modelComparison.realizes_phaseMorphism _),
      representsAt_pointedEquiv_back _ (l.modelComparison.realizes_phaseMorphism _)⟩

private lemma raw
    (F : PieceEmbedding k P P') (x : P.pieceLabel E 0) (y : P'.pieceLabel E 0)
    (e : F.mapLabel (PushesMarking.zero k) x = y)
    {i : PointedFunctor (rawCorner (l.comparisonFamily P 0) x)
        (hullCorner (l.comparisonFamily P 0) x)}
    {j : PointedFunctor (rawCorner (l.comparisonFamily P' 0) y)
        (hullCorner (l.comparisonFamily P' 0) y)}
    (hi : RepresentsEquiv _ _ i) (hj : RepresentsEquiv _ _ j) :
    PointedFunctor.of (rawCorner (l.comparisonFamily P 0) x) (rawCorner (l.comparisonFamily P' 0) y)
      (m.diskAction.one (emptyPlacement F)) (congrArg MarkedObject.wire e) ≫ᵥ j =
    i ≫ᵥ PointedFunctor.strict _ (hullCorner (l.comparisonFamily P' 0) y) (pageEmbeddingFunctor E F)
      (congrArg MarkedObject.label e) := by
  subst y
  apply PointedFunctor.ext
  rw [PointedFunctor.kernel_compose, PointedFunctor.kernel_compose]
  refine RepresentsAt.via_eq (s := ()) ?_ ?_ (l.lamps F (PushesMarking.zero k) (fun _ => x))
  · refine RepresentsAt.comp ?_ ?_
    · exact RepresentsClass.graph ..
    · exact hj.1
  · refine RepresentsAt.comp ?_ ?_
    · exact hi.1
    · exact RepresentsClass.graph ..

lemma marked_square (F : PieceEmbedding k P P') :
    pagePushforward m.diskAction F ≫ᵥ pageEquiv l P' = pageEquiv l P ≫ᵥ path E F := by
  rw [pagePushforward_eq E]
  exact raw l F (P.vacuum E) (P'.vacuum E) (F.mapLabel_vacuum E)
    (representsEquiv l P) (representsEquiv l P')

private lemma strict_dk {X Y : PointedCategory}
    (f : X.dgc ⟶ Y.dgc) {e : f.obj X.basepoint = Y.basepoint}
    (h : (PointedFunctor.strict X Y f e).IsEquivalence) :
    DGCat.DKEquivalence f := by
  rw [← PointedFunctor.marked_strict] at h
  refine (MarkedDG.dk_strict _).mp ⟨(PointedFunctor.fullyFaithful_marked ..).mp h.fullyFaithful,
      fun y => ?_⟩
  obtain ⟨x, p⟩ := h.essentiallySurjective y
  obtain ⟨z⟩ := p.iso (PointedFunctor.represents_marked ..)
  exact ⟨x, _, z, rfl⟩

include l

lemma dk_pageEmbeddingFunctor (F : PieceEmbedding k P P')
    (h : (pagePushforward m.diskAction F).IsEquivalence) :
    DGCat.DKEquivalence (pageEmbeddingFunctor E F) := by
  have w : (path E F).IsEquivalence :=
    (iso_pageEquiv l P).compose_iff.mp
      (by rw [← marked_square]; exact h.compose (iso_pageEquiv ..))
  exact strict_dk (X := pageCategory E P) (Y := pageCategory E P') _ w

lemma generates (P : BoundaryPiece Y) :
    Generates (P.pieceCategory E 0) (fun x : P.pieceLabel E 0 => x.label) := by
  intro y
  obtain ⟨x, h⟩ := (l.modelComparison.dk_toClasses (P.east 0)).2 y
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
    (.of ⟨ClosedExpression.markedObject x E, rfl⟩) h

end Western.Compression

end

end OAI.Geometry.ExoticSphere

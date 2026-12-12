import OAI.CategoryTheory.DG.SeamRelabeling
import OAI.Geometry.Skein.Collar.ComparisonSpan
import OAI.Geometry.Skein.CollaredCut.Decomposition
import OAI.Geometry.Skein.SeamGrammar.HeightDiagrams

/-!
Lifting height diagrams and filling the intervals between levels transfers spatial excision to a
single seam.
-/

/-! Comparing strict cocones. -/

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG CollaredCut
open _root_.CategoryTheory Functor

universe u v u' v'

/-- Strict cocone. -/
structure DiagramCone (I : Type) [SmallCategory I] (C : Type u) [Category.{v} C] where
  base : I ⥤ C
  color : C
  naturality : base ⟶ (const I).obj color

variable {I : Type} [SmallCategory I] {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D]

/-- Literal agreement (using identity casts at the endpoints). -/
structure Match {x y a b : C} (f : x ⟶ y) (g : a ⟶ b) : Prop where
  atSrc : x = a
  atTgt : y = b
  sq : f ≫ eqToHom atTgt = eqToHom atSrc ≫ g

namespace Match

variable {x y a b m n : C} {f : x ⟶ y} {g : a ⟶ b}

lemma of_eq {f' : x ⟶ y} (e : f = f') : Match f f' :=
  ⟨rfl, rfl, by simp only [e, eqToHom_refl, Category.comp_id, Category.id_comp]⟩

lemma eq {f' : x ⟶ y} (h : Match f f') : f = f' := by
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h.sq

lemma trans {k : m ⟶ n} (h : Match f g) (e : Match g k) : Match f k := by
  cases h.atSrc; cases h.atTgt; cases h.eq
  exact e

lemma tail (f : x ⟶ y) (e : y = b) : Match (f ≫ eqToHom e) f := by
  cases e
  exact of_eq (Category.comp_id _)

lemma map (h : Match f g) (F : C ⥤ D) : Match (F.map f) (F.map g) := by
  cases h.atSrc; cases h.atTgt; cases h.eq
  exact of_eq rfl

lemma congr {F G : C ⥤ D} (e : F = G) (f : x ⟶ y) :
    Match (F.map f) (G.map f) := by
  subst G
  exact of_eq rfl

lemma env [HasSlots C] {x y a b : ActiveCat C} {f : x ⟶ y} {g : a ⟶ b}
    (h : Match f.underlying g.underlying) : Match f g := by
  cases ActiveCat.ext h.atSrc
  cases ActiveCat.ext h.atTgt
  exact of_eq (ActiveCat.Hom.ext h.eq)

lemma functor_ext {F G : C ⥤ D}
    (e : ∀ ⦃x y⦄ (f : x ⟶ y), Match (F.map f) (G.map f)) : F = G := by
  refine CategoryTheory.Functor.ext (fun x => (e (𝟙 x)).atSrc) ?_
  intro x y f
  rw [← Category.assoc, ← (e f).sq]
  simp

end Match

namespace DiagramCone

lemma ext {X Y : DiagramCone I C} (i : I)
    (row : ∀ ⦃x y⦄ (f : x ⟶ y), Match (X.base.map f) (Y.base.map f))
    (last : ∀ x, Match (X.naturality.app x) (Y.naturality.app x)) :
    X = Y := by
  cases X; cases Y
  cases Match.functor_ext row
  cases (last i).atTgt
  exact congrArg (DiagramCone.mk _ _) (NatTrans.ext (funext fun x => (last x).eq))

def map (X : DiagramCone I C) (F : C ⥤ D) : DiagramCone I D where
  base := X.base ⋙ F
  color := F.obj X.color
  naturality := {
    app x := F.map (X.naturality.app x)
    naturality _ _ f := by
      change F.map _ ≫ F.map _ = F.map _ ≫ 𝟙 _
      rw [← F.map_comp, X.naturality.naturality]
      erw [Category.comp_id, Category.comp_id]
  }

def Same [Relative D] (X Y : DiagramCone I D) :=
  IsomorphicCocones (ho X.naturality) (ho Y.naturality)

lemma Same.symm [Relative D] {X Y : DiagramCone I D} (h : X.Same Y) : Y.Same X :=
  IsomorphicCocones.symm h

lemma Same.trans [Relative D] {X Y Z : DiagramCone I D} (h : X.Same Y) (k : Y.Same Z) : X.Same Z :=
  IsomorphicCocones.trans h k

lemma transfer [Relative D] (X : DiagramCone I C) {F G : C ⥤ D}
    (t : F ⟶ G) (w : WeakEq t) : (X.map F).Same (X.map G) :=
  IsomorphicCocones.of_we (whiskerLeft X.base t) (t.app X.color) (fun _ => w _) (w _)
    (fun x => (t.naturality (X.naturality.app x)).symm)

end DiagramCone

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory

def heights : CutScale ⥤ VertexString heightGrammar.Node where
  obj s := ⟨s.n, s.height⟩
  map f := ⟨f.atPos, f.strict.monotone, f.equal⟩

abbrev key (s : CutScale) := heights.obj s

abbrev rowContext (s : CutScale) := (key s).barContext

lemma last (s : CutScale) :
    (rowContext s).color s.top = Seam.Color.bimodule (s.height s.top) (s.height 0) :=
  (key s).barContext_top

lemma gap (s : CutScale) (i : s.Gap) :
    (rowContext s).color i.castSucc =
      Seam.Color.arrow (s.height i.castSucc) (s.height i.succ) :=
  (key s).barContext_gap i

lemma increasing (s : CutScale) : IncreasingCtx (rowContext s) := by
  intro i
  cases i using Fin.lastCases with
  | last => erw [last]; trivial
  | cast i => rw [gap]; exact s.rising Fin.castSucc_lt_succ

abbrev closedContext : TermContext Color :=
  ⟨1, fun _ => closedColor⟩

lemma singleton_closedColor : ctx⟦closedColor⟧ = closedContext := by
  refine congrArg (TermContext.mk 1) (funext ?_)
  rintro i
  cases i using Fin.cases
  · rfl
  · exact Fin.elim0 ‹_›

section

variable {s t u : CutScale}

abbrev mapRow (f : s ⟶ t) : rowContext s ⟶ rowContext t :=
  (VertexString.barMap (heights.map f)).underlying

lemma mapRow_id (s) : mapRow (𝟙 s) = 𝟙 _ :=
  congrArg ActiveCat.Hom.underlying ((heights ⋙ VertexString.cyclicBar heightGrammar).map_id s)

lemma mapRow_comp (f : s ⟶ t) (g : t ⟶ u) :
    mapRow (f ≫ g) = mapRow f ≫ mapRow g :=
  congrArg ActiveCat.Hom.underlying ((heights ⋙ VertexString.cyclicBar heightGrammar).map_comp f g)

lemma mapRow_active (f : s ⟶ t) : Active (mapRow f) :=
  (VertexString.barMap _).active

def closeRow (s : CutScale) : rowContext s ⟶ closedContext :=
  ((key s).cycle trivial).underlying ≫ eqToHom singleton_closedColor

private lemma active_cast {x y : TermContext Color} (e : x = y) : Active (eqToHom e) := by
  cases e
  exact Active.id _

lemma closeRow_active (s : CutScale) : Active (closeRow s) :=
  Active.comp (VertexString.cycle ..).active (active_cast _)

lemma mapRow_closeRow (f : s ⟶ t) : mapRow f ≫ closeRow t = closeRow s := by
  have e := (VertexString.augmentation heightGrammar trivial).naturality (heights.map f)
  change _ = _ ≫ 𝟙 _ at e
  rw [Category.comp_id] at e
  unfold closeRow
  rw [← Category.assoc]
  exact congrArg (fun a => a.underlying ≫ eqToHom singleton_closedColor) e

end

abbrev ListAt (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :=
  LabeledScale (SurfacePoints h Y)

def ExtendsLabels (l : ListAt h Y) (φ : Map h Y) : Prop :=
  ∀ i, φ (l.cutScale.height i) = l.label i

def interpolate (l : ListAt h Y) : Map h Y :=
  l.label ∘ Function.invFun l.cutScale.height

lemma tracing (l : ListAt h Y) : ExtendsLabels l (interpolate l) :=
  fun i => congrArg l.label (Function.leftInverse_invFun l.cutScale.rising.injective i)

variable {l m : ListAt h Y} {φ : Map h Y}

lemma ExtendsLabels.select (h : ExtendsLabels l φ) (f : l ⟶ m) : ExtendsLabels m φ := by
  intro i
  rw [← f.drop.equal, h, f.preservesLabel]

variable (s : σ.Split)

def rowAt (l : ListAt h Y) : LabeledRow s (rowContext l.cutScale) :=
  fun i => ⟨labelsAt s (interpolate l) _, increasing _ i⟩

abbrev closedRow : LabeledRow s closedContext :=
  fun _ => ⟨σ.ambient.boundaryData, trivial⟩

lemma follows_closedRow (φ : Map h Y) : Follows (closedRow s) φ := fun _ => rfl

lemma follows_rowAt (e : ExtendsLabels l φ) : Follows (rowAt s l) φ := by
  intro i
  change labelsAt s (interpolate l) _ = _
  have k (j) : interpolate l (l.cutScale.height j) = φ (l.cutScale.height j) :=
    (tracing l j).trans (e j).symm
  cases i using Fin.lastCases with
  | last => erw [last]; simp only [labelsAt, k]
  | cast i => rw [gap]; simp only [labelsAt, k]

lemma realizesMap_mapRow (f : l ⟶ m) :
    RealizesMap (rowAt s l) (rowAt s m) (mapRow f.drop) :=
  (follows_rowAt s (tracing l)).realizesMap (follows_rowAt s ((tracing l).select f)) _

lemma realizesMap_closeRow (l : ListAt h Y) :
    RealizesMap (rowAt s l) (closedRow s) (closeRow l.cutScale) :=
  (follows_rowAt s (tracing l)).realizesMap (follows_closedRow s _) _

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory Opposite SpatialAlgebra Filter

abbrev Lines (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) (P : Topology.Prism) :=
  LabeledScale (CollaredCut.Label h Y.toOpenManifold P)

variable (s : σ.Split) {P : Topology.Prism}

abbrev dropAt (p : P) : Lines h Y P ⥤ ListAt h Y :=
  LabeledScale.map fun d => d.pointLabel p

lemma labelsAt_pp (φ : Band → CollaredCut.Label h Y.toOpenManifold P) (d : HeightDiagram.Color) :
    PiecewiseData (fun p => labelsAt s (fun b => (φ b).pointLabel p) d) := by
  cases d with
  | arrow x y =>
    exact ((φ x).piecewiseSmooth.and (φ y).piecewiseSmooth).mono fun _ k r hr =>
      intervalLabels_smoothFamily (k.1 r hr) (k.2 r hr)
  | bimodule x y =>
    exact ((φ x).piecewiseSmooth.and (φ y).piecewiseSmooth).mono fun _ k r hr =>
      s.cutKeys_wide (k.1 r hr) (k.2 r hr)
  | join _ => exact PiecewiseData.const σ.ambient.boundaryData

def rowFamilyAt (l : Lines h Y P) : RowFamily s (rowContext l.cutScale) P where
  rowAt p := rowAt s ((dropAt p).obj l)
  wide i := labelsAt_pp s (l.label ∘ Function.invFun l.cutScale.height) ((rowContext l.cutScale).color i)

abbrev closedFamily (P : Topology.Prism) : RowFamily s closedContext P :=
  HeightDiagram.constantFamily P (closedRow s)

lemma lift_mapRow {l m : Lines h Y P} (f : l ⟶ m) :
    FamilyMap (rowFamilyAt s l) (rowFamilyAt s m) (mapRow f.drop) :=
  fun p => realizesMap_mapRow s ((dropAt p).map f)

lemma lift_closeRow (l : Lines h Y P) :
    FamilyMap (rowFamilyAt s l) (closedFamily s P) (closeRow l.cutScale) :=
  fun p => realizesMap_closeRow s ((dropAt p).obj l)

def diagramLift : (Label.shift h Y.toOpenManifold).Change (stageShift h) (𝟭 _) where
  fiberMap _ := {
    obj l := (rowFamilyAt s l).context
    map f := (lift_mapRow s f).showAt
    map_id l :=
      (FamilyMap.show_congr _ _ (mapRow_id l.cutScale)).trans (FamilyMap.show_id _)
    map_comp f g :=
      (FamilyMap.show_congr _ _ (mapRow_comp f.drop g.drop)).trans
        ((lift_mapRow s f).show_comp (lift_mapRow s g))
  }
  match_act _ := rfl

abbrev familyClosure (l : Lines h Y P) : (rowFamilyAt s l).context ⟶ (closedFamily s P).context :=
  (lift_closeRow s l).showAt

lemma diagramLift_familyClosure {l m : Lines h Y P} (f : l ⟶ m) :
    ((diagramLift s).fiberMap (op P)).map f ≫ familyClosure s m = familyClosure s l :=
  ((lift_mapRow s f).show_comp (lift_closeRow s m)).symm.trans
    (FamilyMap.show_congr _ _ (mapRow_closeRow f.drop))

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

/-! Closure operation exactly fills the lanes between levels. -/

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open Set

lemma vertex_of_alt (v : Vertex Color) (p : Band) (e : height v = p.val) :
    v = .node p := by
  cases v with
  | left => exact absurd e p.prop.1.ne
  | right => exact absurd e.symm p.prop.2.ne
  | node => exact congrArg Seam.BoundaryVertex.node (Subtype.ext e)

lemma find_span (t : CutScale) (j : t.GapIndex) :
    ∃ i : t.Pos, ∀ u : Increasing ((rowContext t).color i), ∃ e, extent u e = t.cutInterval j := by
  cases j using t.cases_gapIndex with
  | first =>
    use t.top
    rw [last]
    exact fun _ => ⟨false, rfl⟩
  | last =>
    use t.top
    rw [last, t.cutInterval_last]
    exact fun _ => ⟨true, rfl⟩
  | middle i =>
    use i.castSucc
    rw [gap, t.cutInterval_middle]
    exact fun _ => ⟨(), rfl⟩

variable (σ) in
abbrev terminalCollar : CutPort h :=
  .ofAnchoredEdge (σ.closedModel (nullLabeling h Y) trivial) () (by rintro (_|_) <;> rfl)

def labeling (φ : Map h Y) : Labeling h Y heightGrammar :=
  ⟨φ, fun k => Empty.elim k⟩

variable (s : σ.Split) {d : Color}

lemma extendsLabels_labelsAt (φ : Map h Y) (e : Edge d) (y b) :
    labelField ((labelsAt s φ d).sideLabels b) (((unlabeledRealization s).port e).f y) =
      send (((unlabeledRealization s).port e).localDiffeo y)
        ((σ.background (labeling φ)).vertexField (endAt e b) y) := by
  cases d
  all_goals exact (s.colorModel (labeling φ) _).field_port e y b

lemma lip_labelsAt (φ : Map h Y) (a : EdgeLayout anchors d closedColor) (e : Edge d) (y b) :
    (route s a).endpointMark (labelsAt s φ d) (((unlabeledRealization s).port e).f y) b =
      send (σ.ambientPort.localDiffeo y) ((σ.background (labeling φ)).vertexField
          (endAt e b) y) := by
  unfold Embedding.endpointMark BandEmbedding.activePlacement route
  erw [(unlabeledRealization s).rev, Bool.false_xor, extendsLabels_labelsAt, send_comp]
  exact send_germ _ _ (.of_forall ((unlabeledRealization s).f_port a e)) _

lemma off_port {p q : Band} (ed : d = Seam.Color.bimodule p q)
    (a : EdgeLayout anchors d closedColor) :
    (range (terminalCollar σ).port.slot)ᶜ ⊆ range (route s a).ambient.f := by
  subst d
  intro x hx
  have match' := (unlabeledRealization s).embedding_matches a
  rcases window_cases σ.ambient.region x with core | ⟨⟨y|y,t⟩,rfl⟩
  · obtain ⟨z, e⟩ := s.coreMap_surjective ⟨x, core⟩
    exact ⟨z.val,congrArg Subtype.val ((match'.core z).symm.trans e)⟩
  · exact (hx ⟨(y, t), rfl⟩).elim
  · exact ⟨_,match'.aux SingleSeam.leftM (y,t)⟩

abbrev closingTerm (t : CutScale) : Expr (rowContext t) closedColor :=
  (closeRow t).term (0 : Fin 1)

lemma closingTerm_used (t : CutScale) (i : t.Pos) : i ∈ (closingTerm t).used := by
  obtain ⟨j, h⟩ := ((TermContext.active_iff _).mp (closeRow_active t)) i
  have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  subst j
  exact h

abbrev closingLayout (t : CutScale) (i : t.Pos) :=
  (layout (closingTerm t) (increasing t) trivial).edgeLayout i (closingTerm_used t i)

lemma closingLayout_plan (t : CutScale) (i : t.Pos) (e) :
    (closingLayout t i).profiles e = (extent (increasing t i) e).strip := by
  have h : CutInterval.full.strip * (closingLayout t i).profiles e = _ :=
    absolute (closingTerm t) (increasing t) trivial i (closingTerm_used t i) e
  rw [CutInterval.strip_full, one_mul] at h
  exact h

variable (l : ListAt h Y)

abbrev closingPlacement := (realizesMap_closeRow s l (0 : Fin 1)).turn

lemma closingPlacement_g (i) :
    (closingPlacement s l).embeddings i = route s (closingLayout l.cutScale i.val) :=
  (realizesMap_closeRow s l _).turn_g i

lemma lists : (terminalCollar σ).Decomposition (closingPlacement s l) l.cutScale l.label where
  elsewhere := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨l.cutScale.top, closingTerm_used _ _⟩, ?_⟩
    erw [closingPlacement_g]
    exact off_port s (last l.cutScale) _ hx
  interval_boundary y j := by
    obtain ⟨i, he⟩ := find_span l.cutScale j
    obtain ⟨e, he⟩ := he (increasing l.cutScale i)
    let k : (closingTerm l.cutScale).used := ⟨i, closingTerm_used _ _⟩
    let p := closingLayout l.cutScale i
    let x := ((unlabeledRealization s).port e).f y
    have hx : ((closingPlacement s l).embeddings k).base x = (terminalCollar σ).port.f y := by
      rw [closingPlacement_g]
      exact (unlabeledRealization s).f_port p e y
    refine ⟨⟨k, x, hx⟩, ?_, ?_⟩
    · change range (((closingPlacement s l).embeddings k).profile x).mapBand = _
      rw [closingPlacement_g]
      have hd : (route s p).profile x = (p.profiles e).slide :=
        (unlabeledRealization s).d_port p e y
      erw [hd, closingLayout_plan, he]
      exact CutInterval.range_belt _
    · rintro u rfl
      have v : endAt e true = .node (l.cutScale.height u) :=
        vertex_of_alt _ _ (((extent_b (increasing l.cutScale i) e).symm).trans
          ((congrArg CutInterval.b he).trans (l.cutScale.cutInterval_cast u)))
      change ((closingPlacement s l).embeddings k).endpointMark (labelsAt s (interpolate l) _) x
        true = _
      erw [closingPlacement_g, lip_labelsAt, v, ← tracing l u]
      rfl

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory

variable (s : σ.Split)

def movingClosure : CutDiagram (terminalCollar σ).cutCollar where
  toChange := diagramLift s
  active _ _ _ f := (lift_mapRow s f).active (mapRow_active _)
  close _ := familyClosure s
  active_close _ l := (lift_closeRow s l).active (closeRow_active _)
  natural _ := diagramLift_familyClosure s
  reindex _ _ := (Category.id_comp _).symm
  cut P l := by
    refine (terminalCollar σ).cut l
      (a := fun p (i : (closingTerm l.cutScale).used) => ((rowFamilyAt s l).rowAt p i.val).key)
      (fun p => closingPlacement s ((dropAt p).obj l))
      (fun i => (rowFamilyAt s l).wide i.val) ?_ (fun _ => lists s _)
    intro p q
    funext i
    rw [closingPlacement_g, closingPlacement_g]
    rfl

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

/-! `GeometricColor` diagram at stationary vertex. Projects to moving vertex. -/

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory SpatialAlgebra

variable (s : σ.Split)

def constantCone : DiagramCone (ListAt h Y) (ActiveCat (TermContext (GeometricColor h))) where
  base := {
    obj l := ⟨laid (rowAt s l)⟩
    map f := ⟨(realizesMap_mapRow s f).lift, (realizesMap_mapRow s f).active (mapRow_active _)⟩
    map_id l := ActiveCat.Hom.ext
      ((RealizesMap.lift_congr _ _ (mapRow_id l.cutScale)).trans (RealizesMap.lift_id _))
    map_comp f g := ActiveCat.Hom.ext
      ((RealizesMap.lift_congr _ _ (mapRow_comp ..)).trans
        ((realizesMap_mapRow s f).lift_comp (realizesMap_mapRow s g)))
  }
  color := ⟨laid (closedRow s)⟩
  naturality := {
    app l := ⟨(realizesMap_closeRow s l).lift, (realizesMap_closeRow s l).active (closeRow_active _)⟩
    naturality l m f := by
      erw [Category.comp_id]
      exact ActiveCat.Hom.ext (((realizesMap_mapRow s f).lift_comp
            (realizesMap_closeRow s m)).symm.trans
        (RealizesMap.lift_congr _ _ (mapRow_closeRow f.drop)))
  }

abbrev atVertex : DiagramCone (ListAt h Y) (ActiveCat (Index (allSignatures h))) where
  base := CutDiagram.constant (terminalCollar σ).cutCollar ⋙ (movingClosure s).fiberDiagram Topology.Prism.unit
  color := CutDiagram.uncut _ _
  naturality := (movingClosure s).vertexClose (𝟭 _)

abbrev short (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) : ListAt h Y :=
  .one 0 0

lemma constantCone_map_project_constantFamily_unit :
    (constantCone s).map (ComparisonSpan.project_constantFamily_unit_preservesCuts h).activeCat = atVertex s := by
  refine DiagramCone.ext (short h Y) ?_ ?_
  · intro l m f
    apply Match.env
    exact (Match.congr (place_total Topology.Prism.unit).symm (realizesMap_mapRow s f).lift).trans
      (.of_eq (congrArg (HeightDiagram.fiberInclusion h Topology.Prism.unit).map
        (FamilyMap.show_constantFamily (realizesMap_mapRow s f) Topology.Prism.unit).symm))
  · intro l
    apply Match.env
    exact (Match.congr (place_total Topology.Prism.unit).symm (realizesMap_closeRow s l).lift).trans
      (.of_eq (congrArg (HeightDiagram.fiberInclusion h Topology.Prism.unit).map
        (FamilyMap.show_constantFamily (realizesMap_closeRow s l) Topology.Prism.unit).symm))

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory

section

variable {a b : CategoryTheory.DG.Seam} {l m : VertexString a.Node} (φ : a.Change b)

private lemma match_relabelStrings_barMap (f : l ⟶ m) :
    Match (φ.wordMap.rename.raw.map (VertexString.barMap f).underlying)
      (VertexString.barMap (φ.relabelStrings.map f)).underlying :=
  ⟨φ.rawBarMap_end l, φ.rawBarMap_end m, by
    rw [← φ.rawBarMap_eq, ← φ.rawBarMap_eq, φ.rawBarMap_barMap]⟩

private lemma spin_cycle (h : a.Closed) (l : VertexString a.Node) :
    Match (φ.wordMap.rename.raw.map (l.cycle h).underlying)
      ((φ.relabelStrings.obj l).cycle (φ.closed h)).underlying :=
  ⟨φ.rawBarMap_end l,
    (φ.wordMap.rename.raw.obj ctx⟦Seam.Color.join h⟧).normalize_eq.symm,
    by
      have k := φ.rawBarMap_cycle l h
      rw [TermContext.toNormalized_eq, Seam.Change.rawBarMap_eq] at k
      exact k⟩

private lemma match_barMap_of_atPos_eq
    {i j : ℕ} {x x' : Fin (i+1) → a.Node} {y y' : Fin (j+1) → a.Node}
    (f : VertexString.mk i x ⟶ VertexString.mk j y) (g : VertexString.mk i x' ⟶
        VertexString.mk j y')
    (hx : x = x') (hy : y = y') (e : f.atPos = g.atPos) :
    Match (VertexString.barMap f).underlying (VertexString.barMap g).underlying := by
  subst x' y'; cases VertexString.Hom.ext e; exact .of_eq rfl

private lemma cycle_match (h : a.Closed) (e : l = m) :
    Match (l.cycle h).underlying (m.cycle h).underlying := by subst m; exact .of_eq rfl

end

variable {l m : ListAt h Y} {φ : Map h Y}

abbrev forgetHeights (l : ListAt h Y) : VertexString (incidenceDiagram h Y).Node := l.forgetHeights

abbrev forgetHeightsMap (f : l ⟶ m) : forgetHeights l ⟶ forgetHeights m :=
  (LabeledScale.forget _).map f

lemma match_mapRow (e : ExtendsLabels l φ) (f : l ⟶ m) :
    Match ((assign φ).wordMap.rename.raw.map (mapRow f.drop))
      (VertexString.barMap (forgetHeightsMap f)).underlying :=
  (match_relabelStrings_barMap _ _).trans (match_barMap_of_atPos_eq _ _ (funext e)
    (funext (e.select f)) rfl)

lemma match_closeRow (e : ExtendsLabels l φ) :
    Match ((assign φ).wordMap.rename.raw.map (closeRow l.cutScale))
      ((forgetHeights l).cycle trivial).underlying :=
  ((Match.tail _ singleton_closedColor).map _).trans
    ((spin_cycle _ _ _).trans
      (cycle_match _ (congrArg (VertexString.mk _) (funext e))))

variable (s : σ.Split)

lemma erase_match {x y} {a : LabeledRow s x} {b : LabeledRow s y}
    {f : x ⟶ y} (ha : Follows a φ) (hb : Follows b φ) (lf : RealizesMap a b f)
    {u v : TermContext (incidenceDiagram h Y).Color} {g : u ⟶ v}
    (e : Match ((assign φ).wordMap.rename.raw.map f) g) :
    Match ((erase h).raw.map lf.lift) (s.cutLabeling.functor.map g) := by
  have k : Match ((erase h).raw.map lf.lift) ((interpret s φ).map f) :=
    ⟨ha.erase_obj, hb.erase_obj, ha.erase_lift hb lf⟩
  exact (k.trans (e.map s.cutLabeling.raw)).trans
    (.congr (by rw [SubstitutionMap.functor, TermContext.normalization_eq_id]; rfl) g)

def grammarCone (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :
    DiagramCone (ListAt h Y) (ActiveCat (TermContext (incidenceDiagram h Y).Color)) where
  base := LabeledScale.forget _ ⋙ VertexString.cyclicBar (incidenceDiagram h Y)
  color := ⟨ctx⟦Seam.Color.join trivial⟧⟩
  naturality := CategoryTheory.Functor.whiskerLeft (LabeledScale.forget _)
    (VertexString.augmentation (incidenceDiagram h Y) trivial)

lemma constantCone_erase :
    (constantCone s).map (erase h).preservesSlots_raw.toPreservesCuts.activeCat =
      (grammarCone h Y).map s.cutLabeling.preservesSlots.toPreservesCuts.activeCat := by
  refine DiagramCone.ext (short h Y) ?_ ?_
  · intro l m f
    exact Match.env (erase_match s (follows_rowAt s (tracing l))
      (follows_rowAt s ((tracing l).select f)) (realizesMap_mapRow s f)
      (match_mapRow (tracing l) f))
  · intro l
    exact Match.env (erase_match s (follows_rowAt s (tracing l))
      (follows_closedRow s _) (realizesMap_closeRow s l)
      (match_closeRow (tracing l)))

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

variable {F : SpatialAlgebra.GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
variable (s : σ.Split)

lemma grammarCone_same_atVertex (S : ComparisonSpan F E) :
    ((grammarCone h Y).map (s.cutDiagram E).activeCat).Same
      ((atVertex s).map (SpatialAlgebra.labelledDiagram F).activeCat) := by
  change (((grammarCone h Y).map s.cutLabeling.preservesSlots.toPreservesCuts.activeCat).map
      E.activeCat).Same _
  rw [← constantCone_map_project_constantFamily_unit s, ← constantCone_erase s]
  exact ((constantCone s).transfer ((SplitDiagram.forget _ _).map S.classComparison)
      (fun x => DGCat.DKEquivalence.morita (S.we_classComparison x.underlying))).symm.trans
    ((constantCone s).transfer ((SplitDiagram.forget _ _).map S.spatialComparison)
      (fun x => DGCat.DKEquivalence.morita (S.we_spatialComparison x.underlying)))

theorem excises (S : ComparisonSpan F E) (k : Excises (SpatialAlgebra.labelledDiagram F).activeCat) :
    s.Excises E := by
  refine k (movingClosure s) (ho ((s.cutDiagram E).joinCone trivial)) ?_
  rw [res_ho]
  exact grammarCone_same_atVertex s S

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

import OAI.Geometry.Skein.DiskDensity.Criterion
import OAI.Geometry.Skein.DiskDensity.Factorizations
import OAI.Geometry.Skein.DiskDensity.Labels
import OAI.Geometry.Skein.FramedDisk.Shrinking
import OAI.Geometry.Skein.SpatialAlgebra.CoveringPlacements

/-!
The geometric resolution of factorizations proves the disk density criterion for marked surface
diagrams.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open Set Function
variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {p q : Topology.Prismᵒᵖ}

variable {x y z : slotContext h Y p}

abbrev inputLabels (x : slotContext h Y p) := ∀ i, Label (x.boundaryPrisms i)

namespace ActiveMap

variable (f : ActiveMap x y)

abbrev imageMap := (contextProjection h Y).map f.envelopeMap

lemma imageMap_iso : IsIso f.imageMap.underlying.base :=
  inferInstanceAs (IsIso (𝟙 p))

abbrev mapLabels : inputLabels x → inputLabels y := actOnObjects f.imageMap.underlying

lemma imageMap_andThen (g : ActiveMap y z) :
    (f.andThen g).imageMap = f.imageMap ≫ g.imageMap := by
  unfold imageMap
  rw [← envelopeMap_comp, Functor.map_comp]

lemma mapLabels_andThen (g : ActiveMap y z) (u : inputLabels x) :
    (f.andThen g).mapLabels u = g.mapLabels (f.mapLabels u) := by
  unfold mapLabels
  rw [imageMap_andThen]
  rfl

abbrev realization (j : y.indices) : Composition .spaced x.boundaryPrisms (y.boundaryPrisms j) :=
  f.val.hom.term j

def multiLayout : MultiLayout p.unop x.inputSurfaces y.inputSurfaces where
  rows j := (f.realization j).tiles
  sorted j := (f.realization j).fit.spaced rfl
  ordered := InputOrder.Ordered.localOrder f.val.permit
  across h := InputOrder.Ordered.across f.val.permit h
  full := (TermContext.active_iff f.val.hom).mp f.prop

lemma binds (g : ActiveMap y z) :
    (f.andThen g).multiLayout.Binds g.multiLayout f.multiLayout :=
  fun _ => rfl

lemma realizesLayout (u : inputLabels x) (j) :
    RealizesLayout (f.multiLayout.rows j) u (f.mapLabels u j) :=
  realizesLayout_take (f.realization j) u

lemma fields (j) (t) :
    bandIncl '' (Index.operations f.imageMap.underlying j).supportRegion t =
      windows (f.multiLayout.rows j) t :=
  image_supportRegion_eq_windows (f.realization j) t

lemma ext (g : ActiveMap x y) (u : inputLabels x)
    (e : f.multiLayout = g.multiLayout) (k : f.mapLabels u = g.mapLabels u) : f = g :=
  Subtype.ext (ProjectionSubcategory.Mor.ext (TermContext.hom_ext fun j =>
    take_unique (t := f.realization j) (v := g.realization j) u
      (congrArg (fun r => r.rows j) e) (congrFun k j)))

lemma realize (a : MultiLayout p.unop x.inputSurfaces y.inputSurfaces)
    (u : inputLabels x) (v : inputLabels y)
    (h : ∀ j, RealizesLayout (a.rows j) u (v j)) :
    ∃ f : ActiveMap x y, f.multiLayout = a ∧ f.mapLabels u = v := by
  choose t ht emit using fun j => (h j).take (a.fit j)

  obtain ⟨rows, s, o, b, m⟩ := a
  have : (fun j => (t j).tiles) = rows := funext ht
  subst rows
  let r : x.obj ⟶ y.obj :=
    ⟨t, (MultiLayout.mk _ s o @b m).separate⟩
  exact ⟨⟨⟨r, ⟨o, @b⟩⟩, (TermContext.active_iff r).mpr m⟩, rfl, funext emit⟩

end ActiveMap

variable {d : D → I} {s : MarkedInputs h}

namespace Factorization

variable {w : PointContext h Y}

abbrev layout (a : Factorization d w s.input p) :=
  a.factor.multiLayout.layout (Y ∘ d) a.source.loc

abbrev inputLabels (a : Factorization d w s.input p) : DiskDensity.inputLabels a.source :=
  actOnObjects a.inputMap.underlying s.marks

variable {a c : Factorization d w s.input p}

lemma bind_multiLayout {m : ActiveMap a.source c.source}
    (h : (across d m).andThen c.factor = a.factor) :
    a.factor.multiLayout.Binds c.factor.multiLayout m.multiLayout := by
  rw [← h]
  exact (across d m).binds c.factor

namespace Refinement
variable (t : Refinement a c)

lemma send : t.middle.mapLabels a.inputLabels = c.inputLabels :=
  congrArg (fun f => actOnObjects f.underlying s.marks) t.fit

include t in
lemma layout_le (j) : a.layout j ≤ c.layout j :=
  (MultiLayout.refines_iff (Y ∘ d) a.source.loc c.source.loc ..).mp
    (bind_multiLayout t.bind).refines j

include t in
lemma composite_eq : a.composite = c.composite := by
  change _ ≫ a.factor.imageMap = _ ≫ c.factor.imageMap
  rw [← t.bind, ActiveMap.imageMap_andThen, ← Category.assoc]
  exact congrArg (fun f => f ≫ _) t.fit

lemma unique (t' : Refinement a c) : t = t' := by
  have h := t.middle.ext t'.middle a.inputLabels
    ((bind_multiLayout t.bind).unique (bind_multiLayout t'.bind))
    (t.send.trans t'.send.symm)
  cases t; cases t'; cases h; rfl

end Refinement

abbrev ChamberInterior := diskCylinder.inside.X

lemma make_refinement (ne : Nonempty ChamberInterior)
    (e : a.composite = c.composite) (h : ∀ j, a.layout j ≤ c.layout j) :
    Nonempty (Refinement a c) := by
  have r : a.factor.multiLayout.Refines c.factor.multiLayout :=
    (MultiLayout.refines_iff (Y ∘ d) a.source.loc c.source.loc ..).mpr h
  obtain ⟨g, b⟩ := r.factor
  have em : a.factor.mapLabels a.inputLabels = c.factor.mapLabels c.inputLabels :=
    congrArg (fun f => actOnObjects f.underlying s.marks) e
  have script (j) : RealizesLayout (g.rows j) a.inputLabels (c.inputLabels j) := by
    intro t
    refine b.runs ?_ (fun i => c.factor.realizesLayout c.inputLabels i t) j
    rw [← em]
    exact fun i => a.factor.realizesLayout a.inputLabels i t
  obtain ⟨m, rfl, k⟩ :=
    ActiveMap.realize (x := a.source) (y := c.source) g a.inputLabels c.inputLabels script
  have bind : (across d m).andThen c.factor = a.factor := by
    refine ActiveMap.ext _ _ a.inputLabels (MultiLayout.ext _ _ b) ?_
    rw [ActiveMap.mapLabels_andThen, em]
    exact congrArg c.factor.mapLabels k
  refine ⟨⟨m, bind, ?_⟩⟩
  have := c.factor.imageMap_iso
  refine ReflectedTrace.cancel s.marks (fun _ => ne) c.factor.imageMap ?_
  change (_ ≫ (across d m).imageMap) ≫ _ = _
  rw [Category.assoc, ← ActiveMap.imageMap_andThen, bind]
  exact e

end Factorization

variable {w : PointContext h Y}

abbrev imageLabels (f : operationMap s w p) : inputLabels (pulledContext w p) :=
  actOnObjects f.underlying s.marks

structure Shapes (d : D → I) {k : ℕ} (σ : Fin k → D)
    (g : MultiLayout p.unop ((Y ∘ d) ∘ σ) w.inputSurfaces)
    (f : operationMap s w p) : Prop where
  framed (j) : Framed (g.rows j) (imageLabels f j).underlyingFrame
  fields (j t) : bandIncl '' (Index.operations f.underlying j).supportRegion t ⊆ windows (g.rows j) t

lemma shapes_iff {k : ℕ} (σ : Fin k → D)
    (g : MultiLayout p.unop ((Y ∘ d) ∘ σ) w.inputSurfaces)
    (f : operationMap s w p)
    (l : ∀ j, Layout p.unop (Y ∘ d) (w.inputSurfaces j))
    (rows : ∀ j, (g.layout (Y ∘ d) σ j).rows = (l j).rows) :
    Shapes d σ g f ↔ (extractOperations f).Grids l := by
  have hard (j) :
      StrictlyCompatible (l j) ((extractOperations f).placementFamily j) ↔
        Framed (g.rows j) (imageLabels f j).underlyingFrame ∧
          ∀ t, bandIncl '' (Index.operations f.underlying j).supportRegion t ⊆ windows (g.rows j) t := by
    rw [strictlyCompatible_iff_framed, ← rows j]
    exact and_congr (framed_pre σ _) (forall_congr' fun t => by
      erw [placementFamily_field, windows_pre])
  exact ⟨fun h j => (hard j).mpr ⟨h.framed _, h.fields _⟩,
    fun h => ⟨fun j => ((hard j).mp (h j)).1, fun j => ((hard j).mp (h j)).2⟩⟩

lemma Factorization.grids (a : Factorization d w s.input p) :
    (extractOperations a.composite).Grids a.layout := by
  apply (shapes_iff a.source.loc a.factor.multiLayout _ _ (fun _ => rfl)).mp
  refine ⟨fun j => (a.factor.realizesLayout a.inputLabels j).framed, fun j t => ?_⟩
  rw [← a.factor.fields]
  exact image_mono (ReflectedTrace.subfield a.inputMap a.factor.imageMap j t)

lemma grids_realize (conn : ConnectedSpace Factorization.ChamberInterior)
    (f : operationMap s w p)
    {l : ∀ j, Layout p.unop (Y ∘ d) (w.inputSurfaces j)}
    (hg : (extractOperations f).Grids l) :
    ∃ a : Factorization d w s.input p, a.composite = f ∧
      ∀ j, (a.layout j).rows = (l j).rows := by
  obtain ⟨k, σ, g, hg'⟩ := MultiLayout.number _ l
  have h := (shapes_iff _ _ _ _ hg').mpr hg
  obtain ⟨A, u, script⟩ := g.cast h.framed
  let y : slotContext _ (Y ∘ d) p :=
    ⟨⟨k, fun i => ⟨σ i, A i⟩⟩, trivial⟩
  obtain ⟨t, eq, em⟩ := ActiveMap.realize (x := mapSlotContext d y) (y := pulledContext w p)
    g u (imageLabels f) script
  subst g
  have := t.imageMap_iso
  have fields (j) (r) :
      (Index.operations f.underlying j).supportRegion r ⊆
        (Index.operations t.imageMap.underlying j).supportRegion r := by
    have rib_inj : Injective (bandIncl (Y := w.inputSurfaces j)) := by
      rintro ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ e; cases e; rfl
    apply (image_subset_image_iff rib_inj).mp
    erw [t.fields]
    exact h.fields j r
  obtain ⟨b, hb⟩ := (ReflectedTrace.factors_iff s.marks (fun _ => conn) t.imageMap f).mpr
    ⟨fields, u, em⟩
  exact ⟨⟨y, t, b⟩, hb, hg'⟩

namespace Factorization
variable (a : Factorization d w s.input p) (r : p ⟶ q)

lemma rows_lift (j) :
    (a.lift r).factor.multiLayout.rows j =
      (a.factor.multiLayout.rows j).map (InputRect.pull r.unop) :=
  congrArg (fun f => (IndexedBoundary.read (f.hom.term j)).tiles) (a.factor_lift r)

lemma layout_lift (j) :
    (a.lift r).layout j = (a.layout j).pull r.unop := by
  refine Layout.ext ?_ rfl
  change ((a.lift r).factor.multiLayout.rows j).map _ =
    ((a.factor.multiLayout.rows j).map _).map _
  erw [rows_lift, List.map_map, List.map_map]
  rfl

abbrev activeMapLabel : FamilyLabel s.slots (boundary w) (Y ∘ d) p.unop :=
  .mk (extractOperations a.composite) a.layout a.grids

lemma activeMapLabel_lift :
    a.activeMapLabel.pull r.unop = (a.lift r).activeMapLabel := by
  have h : ((extractOperations a.composite).pull r.unop).Grids
      (fun j => (a.layout j).pull r.unop) :=
    (a.activeMapLabel.pull r.unop).grids
  change FamilyLabel.mk _ _ h = _
  have c :
      extractOperations (a.lift r).composite = (extractOperations a.composite).pull r.unop := by
    rw [← composite_lift, extractOperations_natural]
  unfold activeMapLabel
  congr 1
  · exact c.symm
  · exact (funext <| a.layout_lift r).symm

end Factorization

private lemma rows_le {Z : Manifold.Collars.OrientedManifold 2}
    {a b : Layout p.unop Y Z} (e : a.rows = b.rows) : a ≤ b :=
  fun r hr => ⟨r, e ▸ hr, .refl r⟩

def capture (conn : ConnectedSpace Factorization.ChamberInterior) :
    ModelsFactorizations d w s.input (factorizationPresentation s w (Y ∘ d)) where
  draw a := a.activeMapLabel
  depicts a := interpretOperations_extractOperations _
  lift a r := a.activeMapLabel_lift r
  refinement a c := by
    refine Iff.trans ?_ (a.activeMapLabel.rel c.activeMapLabel).symm
    constructor
    · rintro ⟨t⟩
      exact ⟨congrArg extractOperations t.composite_eq, t.layout_le⟩
    · rintro ⟨e, h⟩
      exact Factorization.make_refinement inferInstance (extractOperations_injective e) h
  thin _ _ := ⟨Factorization.Refinement.unique⟩
  cast {p} y := by
    change FamilyLabel s.slots (boundary w) (Y ∘ d) p.unop at y
    obtain ⟨a, e, h⟩ := grids_realize conn (interpretOperations y.operationFamily) y.grids
    have c : a.activeMapLabel.operationFamily = y.operationFamily := congrArg extractOperations e
    exact ⟨a, (y.rel a.activeMapLabel).mpr ⟨c.symm, fun j => rows_le (h j).symm⟩,
      (a.activeMapLabel.rel y).mpr ⟨c, fun j => rows_le (h j)⟩⟩

open OAI.Topology.PrismDescent

lemma captured [Descent] (conn : ConnectedSpace Factorization.ChamberInterior)
    (sq : SlotContractions s.slots) (stock : CoversDisks (Y ∘ d)) :
    WeakEq (nerveMap (forgetLift d w s.input)) :=
  (capture conn).we (factorizationPresentation_resolves _ _ _ sq stock)

end

end OAI.Geometry.Skein.DiskDensity

/-! Comparison over the vertical Kan indexing category. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open _root_.CategoryTheory.Functor

section
open OAI.CategoryTheory.DG.PrismAction

universe v u
variable {C : Type u} [Category.{v} C] [Relative C] [Finality C] [PointwiseConservative C]
  [ExtendsLeft C]

private lemma total_plain {X Y : Topology.Prismᵒᵖ ⥤ C} (hx : standardAction.IsLocal X)
    (hy : standardAction.IsLocal Y)
    (e : DerivedHom X Y) (h : HocolimIso e) : IsIso e := by
  refine FiberHocolimIso.isIso (fun p => ?_) hx hy
  have a : HomotopyFinal (standardAction.rays p) := homotopyFinal_join_left p
  exact ((a.preservesHocolim Y).prefix_iff (𝟭 _) _).mp
    (((a.preservesHocolim X).paste_iff (Z := Y) (𝟭 _) e).mpr h)

variable {J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
variable [Saturated C] {m : PrismAction J} {u : I ⥤ J} {r : Topology.Prismᵒᵖ ⥤ J}

private lemma total_square (c : standardAction.Commutes m r)
    {X : I ⥤ C} {Y Z : J ⥤ C}
    (hz : m.IsLocal Z)
    (v : K ⥤ Comma u r) (hv : HomotopyFinal v)
    (w : HocolimEquiv (v ⋙ Comma.snd u r) (Y := r ⋙ Z)
      (ho (whiskerRight (whiskerLeft v (Comma.natTrans u r)) Z)))
    (p : Topology.Prismᵒᵖ)
    (e : DerivedHom X (u ⋙ Y)) (he : m.ReflectedLan u e) (t : DerivedHom Y Z)
    (ht : IsIso (e ≫ res u t)) :
    IsIso (hoEval (r.obj p) t) := by
  have me : standardAction.ReflectedLan (Comma.snd u r) (Y := r ⋙ Y) (commaBaseChange u r e) :=
    he.res_of_lan (Comma.natTrans u r) c fun hg => hg.commaBaseChange _
  have : IsIso (res r t) := by
    apply total_plain (me.isLocal compatibleJoin_standardAction) (hz.res c)
    apply ((me.hocolimEquiv compatibleJoin_standardAction).then_iff (Z := r ⋙ Z) (𝟭 _) _).mp
    rw [← commaBaseChange_post, commaBaseChange]
    erw [HocolimEquiv.pre_iff]
    erw [← (hv.preservesHocolim _).paste_iff, res_ho]
    exact w
  rw [← hoEval_res]
  infer_instance

end

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} (d : D → I)
  (x : PointContext h Y)

lemma KanIndex.chart_final : HomotopyFinal (KanIndex.chart d x) := by
  have := rightAdjointOfUnit _ (KanIndex.chart_unit d x)
  exact HomotopyFinal.right_adjoint _

private lemma sees_step (z : DiskDensity.Envelope h Y) {p : Topology.Prismᵒᵖ}
    (r : z.underlying.base ⟶ p) :
    Cocart (Envelope.base _) ((contextProjection h Y).map (pullbackStep z r)) := by
  rw [contextProjection_step]
  exact Envelope.cocart_step ..

private lemma sectionAt_tight :
    Envelope.HasPrismExtension (sectionAt x ⋙ contextProjection h Y) :=
  ⟨PrismAction.standardAction, PrismAction.compatibleJoin_standardAction,
      Envelope.commutesWithPrisms_plain _ rfl fun p _ =>
    sees_step ((sectionAt x).obj p) _⟩

private lemma sourceFunctor_tight :
    Envelope.HasPrismExtension (KanIndex.sourceFunctor d x ⋙ contextProjection h (Y ∘ d)) := by
  have t := (KanIndex.baseChangeFunctor d x).preservesLift
  refine ⟨(KanIndex.baseChangeFunctor d x).prismAction,
      t.compatibleJoin PrismAction.compatibleJoin_standardAction, ?_⟩
  rw [Envelope.commutesWithPrisms_iff]
  exact ⟨t.commutes, fun k p => sees_step k.edge (PrismAction.inL k.grade p)⟩

variable {d} {F : GlobalDiagram h}

private lemma matches_view (a : NerveEquivalence h Y d) (hr : RespectsDiskTests F) :
    HocolimEquiv (KanIndex.project d x) (Y := sectionAt x ⋙ evalDiagram h Y F)
      (ho (whiskerRight (KanIndex.triangle d x) (evalDiagram h Y F))) := by
  refine hr.narrow (sourceFunctor_tight d x) (sectionAt_tight x) (KanIndex.project d x)
    (whiskerRight (KanIndex.triangle d x) (contextProjection h Y)) ?_
  intro b
  exact (hocolimEquivD_iff (Y := observed x b.testObject) _ (assemble d x b.testObject)).mpr
    (a x b.signature b.fill)

theorem NerveEquivalence.detectsIsomorphisms
    [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat] [Saturated DGCat]
    (a : NerveEquivalence h Y d) (s : PrismLocal F) (r : RespectsDiskTests F) :
    DetectsIsomorphisms h Y d F := by
  intro X G e t he ht y hy
  obtain ⟨x, rfl⟩ := DiskDensity.vertex y hy
  exact total_square (commutes_sectionAt x) (here_evalDiagram s)
    (KanIndex.chart d x) (KanIndex.chart_final d x) (matches_view x a r)
    pointBase e he t ht

end

end OAI.Geometry.Skein.DiskDensity

/-! ## Disk density, final assembly -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open Set Function
variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {p q : Topology.Prismᵒᵖ}

open FramedDisk

private def fromTip {c : Background h diskCylinder} (T : ShrinkHomotopy c) : SlotContraction c where
  homotopy := T.op
  start := T.start
  pp := T.plotSmooth
  tip := center
  fix := T.fixed _
  bounded := ⟨_, T.compact, subset_closure⟩
  shrinks _ m := by
    have eq (n : ℕ) : (((T.op 1).placements ()).f)^[n] = ((T.pow n).placements ()).f := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ', ShrinkHomotopy.pow, ih, iterateUnary, CylinderMovie.nest_e]
        rfl
    filter_upwards [T.small m] with n hn x
    rw [eq]
    exact hn (mem_range_self x)

def MarkedInputs.slotContractions (s : MarkedInputs h) (tips : HasShrinkHomotopies) :
    SlotContractions s.slots :=
  fun i => fromTip (tips h (s.sig i) ⟨s.label i⟩).some

theorem nerveEquivalence {d : D → I} (tips : HasShrinkHomotopies) (stock : CoversDisks (Y ∘ d)) :
    NerveEquivalence h Y d := by
  intro x n c m
  have := Topology.PrismDescent.descent
  exact captured CoverMaps.connected_diskCylinder ((MarkedInputs.mk n c m).slotContractions tips)
    stock

theorem density (tips : HasShrinkHomotopies) : Density where
  surjectiveOnMarks _ _ _ stock := (nerveEquivalence tips stock).surjectiveOnMarks
  detectsIsomorphisms _ _ stock _ := (nerveEquivalence tips stock).detectsIsomorphisms

end

end OAI.Geometry.Skein.DiskDensity

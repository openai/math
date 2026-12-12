import OAI.Geometry.ExoticSphere.Holonomy.HeightSlices
import OAI.Geometry.ExoticSphere.Holonomy.SlotGroupoids

/-!
The fundamental groupoid of a disjoint patch region is equivalent to the sum of the groupoids of its
patches.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

namespace HeightCuts

open OAI.CategoryTheory.DG _root_.CategoryTheory AtlasContexts _root_.Topology
  OAI.CategoryTheory.GroupoidCoefficients SumGroupoid

local notation "FG" => FundamentalGroupoid
local notation "π₁" => FundamentalGroupoid.map

section Clopen

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Retraction of a clopen embedding (given a point). -/
lemma split_back (f : C(S, T)) (hf : IsEmbedding f)
    (cl : IsClopen (range f)) (x : S) :
    ∃ r : C(T, S), r.comp f = ContinuousMap.id _ := by
  classical
  let r := fun y => if h : y ∈ range f then h.choose else x
  have fr (y) (h : y ∈ range f) : f (r y) = y := by
    rw [show r y = h.choose from dite_eq_left h]
    exact h.choose_spec
  have c : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ range f
    · exact cl.isOpen.continuousOn_iff.mp
        (hf.continuousOn_iff.mpr (continuousOn_id.congr fr)) h
    · exact cl.isClosed.isOpen_compl.continuousOn_iff.mp
        (continuousOn_const.congr fun _ hn => dite_eq_right hn) h
  exact ⟨⟨r, c⟩, ContinuousMap.ext fun z => hf.injective (fr _ (mem_range_self z))⟩

lemma faithful_clopen (f : C(S, T)) (hf : IsEmbedding f)
    (cl : IsClopen (range f)) :
    (π₁ f).Faithful := by
  constructor
  intro x y a b e
  obtain ⟨r, h⟩ := split_back f hf cl x.as
  have : (π₁ f ⋙ π₁ r).Faithful := by
    rw [← FundamentalGroupoid.map_comp, h, FundamentalGroupoid.map_id]
    infer_instance
  exact (π₁ f ⋙ π₁ r).map_injective (congrArg (π₁ r).map e)

lemma path_clopen {V : Set T} (cl : IsClopen V) {a b : T}
    (p : Path a b) (ha : a ∈ V) :
    ∀ t, p t ∈ V :=
  fun t =>
    (isPreconnected_range p.continuous).subset_isClopen cl
      ⟨a, ⟨0, p.source⟩, ha⟩ (mem_range_self t)

lemma full_clopen (f : C(S, T)) (hf : IsEmbedding f)
    (cl : IsClopen (range f)) :
    (π₁ f).Full := by
  constructor
  intro x y a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    choose q hq using path_clopen cl p (mem_range_self x.as)
    let p' : Path x.as y.as := {
      toFun := q
      continuous_toFun := hf.continuous_iff.mpr (by
        rw [show f ∘ q = p from funext hq]
        exact p.continuous)
      source' := hf.injective ((hq _).trans p.source)
      target' := hf.injective ((hq _).trans p.target)
    }
    have e : p'.map f.continuous = p := Path.ext (funext hq)
    exact ⟨⟦p'⟧, congrArg Path.Homotopic.Quotient.mk e⟩

end Clopen

variable {A : Atlas} {l : A.Label}

abbrev pushGroupoids (s : A.Decomposable) {x y : ActiveContexts A} (f : x ⟶ y) :
    x.underlying.PathGroupoid ⥤ y.underlying.PathGroupoid :=
  (AtlasContexts.slotGroupoids false s).activeTransport f.active

lemma pushGroupoids_comp (s : A.Decomposable) {x y z : ActiveContexts A} (f : x ⟶ y) (g : y ⟶ z) :
    pushGroupoids s (f ≫ g) = pushGroupoids s f ⋙ pushGroupoids s g :=
  (AtlasContexts.slotGroupoids false s).activeTransport_comp f.active g.active

lemma level_ext {x : AtlasContexts A} (hp : x.prism = Topology.Prism.unit)
    {Y : Type} [Groupoid.{0} Y]
    {F G : x.PathGroupoid ⥤ Y} (h : ∀ i, x.includeConstant i ⋙ F = x.includeConstant i ⋙ G) :
    F = G := by
  have e : x.constantPaths ⋙ F = x.constantPaths ⋙ G :=
    SumGroupoid.ext (fun i => h i)
  have := congrArg ((x.atPoint x.prism.point) ⋙ ·) e
  change _ ⋙ _ = _ ⋙ _ at this
  rwa [← Functor.assoc, ← Functor.assoc, x.unit_atPoint_constantPaths hp,
    Functor.id_comp, Functor.id_comp] at this

namespace PatchFamily

abbrev pointContext (g : PatchFamily A l) := g.patchContexts Topology.Prism.unit

abbrev slot (g : PatchFamily A l) (i : Fin g.n) := (A.productChart (g.label i)).surface.X

structure Chart (g : PatchFamily A l) (T : Type) [TopologicalSpace T] where
  p : T → (A.productChart l).surface.X
  embed : IsEmbedding p
  image : range p = g.region

namespace Chart

variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  {g g' : PatchFamily A l} (c : Chart g T)

lemma wireTransport (i : Fin g.n) :
    ∃ f : C(g.slot i, T), c.p ∘ f = (g.place i).f := by
  have h (x : g.slot i) : (g.place i).f x ∈ range c.p :=
    c.image ▸ mem_iUnion.mpr ⟨i, mem_range_self x⟩
  choose f e using h
  have e' : c.p ∘ f = (g.place i).f := funext e
  have cf := c.embed.continuous_iff.mpr (e'.symm ▸ (g.place i).embedding.continuous :
    Continuous (c.p ∘ f))
  exact ⟨⟨f, cf⟩, e'⟩

def into (i : Fin g.n) : C(g.slot i, T) := (c.wireTransport i).choose

lemma value (i : Fin g.n) (x) : c.p (c.into i x) = (g.place i).f x :=
  congrFun (c.wireTransport i).choose_spec x

lemma embedding_into (i : Fin g.n) : IsEmbedding (c.into i) :=
  .of_comp (c.into i).continuous c.embed.continuous
    (by rw [show c.p ∘ (c.into i) = (g.place i).f from funext (c.value i)]
        exact (g.place i).embedding.isEmbedding)

lemma range_into (i : Fin g.n) :
    range (c.into i) = c.p ⁻¹' range (g.place i).f := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, (c.value i x).symm⟩
  · rintro ⟨x, h⟩; exact ⟨x, c.embed.injective ((c.value i x).trans h)⟩

lemma cover (t : T) : ∃ i, t ∈ range (c.into i) := by
  obtain ⟨i, h⟩ := mem_iUnion.mp (c.image ▸ mem_range_self t : c.p t ∈ g.region)
  exact ⟨i, c.range_into i ▸ h⟩

lemma disjoint_images {i j} (ne : i ≠ j) : Disjoint (range (c.into i)) (range (c.into j)) := by
  rw [range_into, range_into]
  exact Disjoint.preimage c.p (g.disjoint ne)

lemma open_into (i) : IsOpen (range (c.into i)) :=
  c.range_into i ▸ (g.place i).embedding.isOpen_range.preimage c.embed.continuous

lemma clopen_into (i) : IsClopen (range (c.into i)) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_), c.open_into i⟩
  intro t ht
  obtain ⟨j, m⟩ := c.cover t
  have ne : j ≠ i := by rintro rfl; exact ht m
  exact ⟨_, fun _ h => disjoint_left.mp (c.disjoint_images ne) h, c.open_into j, m⟩

def span : g.pointContext.underlying.EndpointGroupoid ⥤ FG T :=
  CategoryTheory.Sigma.desc fun i => π₁ (c.into i)

lemma span_equiv : c.span.IsEquivalence := by
  refine ⟨SumGroupoid.faithful _ (fun i =>
      faithful_clopen _ (c.embedding_into i) (c.clopen_into i)),
    SumGroupoid.full _ (fun i => full_clopen _ (c.embedding_into i) (c.clopen_into i)) ?_, ⟨?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ f
    induction f using Path.Homotopic.Quotient.ind with
    | mk p =>
      have h := path_clopen (c.clopen_into i) p (mem_range_self x.as) 1
      rw [p.target] at h
      by_contra ne
      exact disjoint_left.mp (c.disjoint_images ne) h (mem_range_self y.as)
  · rintro ⟨t⟩
    obtain ⟨i, x, rfl⟩ := c.cover t
    exact ⟨⟨i, ⟨x⟩⟩, ⟨Iso.refl _⟩⟩

def frame : g.pointContext.underlying.PathGroupoid ⥤ FG T :=
  g.pointContext.underlying.atPoint Topology.Prism.unit.point ⋙ c.span

lemma frame_equiv : c.frame.IsEquivalence := by
  have : (g.pointContext.underlying.constantPaths ⋙ c.frame).IsEquivalence := by
    rw [frame, ← Functor.assoc, constantPaths_atPoint, Functor.id_comp]
    exact c.span_equiv
  have hr (x : AtlasContexts A) : x.constantPaths.IsEquivalence := inferInstance
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ g.pointContext.underlying.constantPaths _
    (hr _) this

lemma level_frame (i : Fin g.n) :
    g.pointContext.underlying.includeConstant i ⋙ c.frame = π₁ (c.into i) := by
  rw [frame, ← Functor.assoc, includeConstant_atPoint]
  rfl

lemma frame_square (c' : Chart g' T') (s : A.Decomposable) (f : g.pointContext ⟶ g'.pointContext)
    (h : f ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit)
    (a : C(T, T')) (e : ∀ t, c'.p (a t) = c.p t) :
    pushGroupoids s f ⋙ c'.frame = c.frame ⋙ π₁ a := by
  refine level_ext rfl (fun i => ?_)
  obtain ⟨j, hj⟩ := exists_hit f i
  let u := (embeddingFamily f.underlying hj).embedding Topology.Prism.unit.point
  have hu : embeddingFamily f.underlying hj = .constFamily _ u :=
    EmbeddingFamily.ext (fun p => by
      obtain rfl : p = Topology.Prism.unit.point := Subsingleton.elim (α := Topology.Prism.unit) _ _
      rfl)
  rw [← Functor.assoc, ← Functor.assoc, pushGroupoids,
    includeConstant_along_hold s f.active hj u hu, Functor.assoc, c'.level_frame,
    c.level_frame, ← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  refine congrArg _ (ContinuousMap.ext fun x => c'.embed.injective ?_)
  change c'.p (c'.into j (u.base x)) = c'.p (a (c.into i x))
  rw [e, c.value, c'.value]
  have eq := inclusion_comp g' f hj
  rw [h] at eq
  exact (congrArg (fun b => b.base Topology.Prism.unit.point x) eq).symm

lemma hits_of_dense (c' : Chart g' T') (s : A.Decomposable)
    (hd : Dense g.region)
    (a : C(T, T')) (e : ∀ t, c'.p (a t) = c.p t) :
    MeetsComponents (π₁ a).obj := by
  rintro ⟨t⟩
  obtain ⟨j, x, rfl⟩ := c'.cover t
  obtain ⟨z, ⟨y, rfl⟩, hz⟩ := hd.inter_open_nonempty _ (g'.place j).embedding.isOpen_range
    ⟨_, mem_range_self x⟩
  obtain ⟨t, ht⟩ := (c.image.symm ▸ hz : _ ∈ range c.p)
  refine ⟨⟨t⟩, ?_⟩
  have h : a t = c'.into j y := c'.embed.injective (by rw [e, c'.value, ht])
  let : PathConnectedSpace (g'.slot j) := (s (g'.label j)).path
  exact ⟨⟦(show Path (a t) (c'.into j x) from h ▸
    (PathConnectedSpace.somePath y x).map (c'.into j).continuous)⟧⟩

end Chart

def canonical (g : PatchFamily A l) : Chart g g.region where
  p := Subtype.val
  embed := .subtypeVal
  image := Subtype.range_val

lemma hits_of_dense {g g' : PatchFamily A l}
    (s : A.Decomposable) (f : g.pointContext ⟶ g'.pointContext)
    (h : f ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit)
    (sub : g.region ⊆ g'.region)
    (hd : Dense g.region) :
    MeetsComponents (pushGroupoids s f).obj := by
  let a : C(g.region, g'.region) := ⟨Set.inclusion sub, continuous_inclusion sub⟩
  have := g.canonical.frame_equiv
  have := g'.canonical.frame_equiv
  exact (g.canonical.hits_of_dense g'.canonical s hd a (fun _ => rfl)).pullback _ _
    (g.canonical.frame_square g'.canonical s f h a (fun _ => rfl))

/-- Chart for a subset inside a larger region. -/
def slice {g g' : PatchFamily A l} (sub : g.region ⊆ g'.region)
    {L : Set g'.region} (h : L = Subtype.val ⁻¹' g.region) :
    Chart g L where
  p := Subtype.val ∘ Subtype.val
  embed := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  image := by
    subst L
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact y.prop
    · exact fun hx => ⟨⟨⟨x, sub hx⟩, hx⟩, rfl⟩

end PatchFamily
end HeightCuts

namespace HeightCuts

open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.GroupoidCoefficients SumGroupoid

variable {A : Atlas}

namespace PatchFamily

open VanKampen

theorem weave_square {l : A.Label} (s : A.Decomposable)
    {w n e d : PatchFamily A l}
    (i : w.pointContext ⟶ n.pointContext) (j : w.pointContext ⟶ e.pointContext)
    (u : n.pointContext ⟶ d.pointContext) (v : e.pointContext ⟶ d.pointContext)
    (sq : i ≫ u = j ≫ v)
    (hi : i ≫ n.inclusion Topology.Prism.unit = w.inclusion Topology.Prism.unit)
    (hj : j ≫ e.inclusion Topology.Prism.unit = w.inclusion Topology.Prism.unit)
    (hu : u ≫ d.inclusion Topology.Prism.unit = n.inclusion Topology.Prism.unit)
    (hv : v ≫ d.inclusion Topology.Prism.unit = e.inclusion Topology.Prism.unit)
    (bot : d.region = n.region ∪ e.region)
    (top : w.region = n.region ∩ e.region)
    (dense : Dense w.region) :
    PushoutSquare (pushGroupoids s i) (pushGroupoids s j) (pushGroupoids s u)
      (pushGroupoids s v) := by
  let L : Set d.region := Subtype.val ⁻¹' n.region
  let R : Set d.region := Subtype.val ⁻¹' e.region
  have sn : n.region ⊆ d.region := bot ▸ subset_union_left
  have se : e.region ⊆ d.region := bot ▸ subset_union_right

  have sw : w.region ⊆ d.region := top ▸ inter_subset_left.trans sn
  let x : Chart w ↑(L ∩ R) := slice sw (by rw [top]; rfl)
  let y : Chart n L := slice sn rfl
  let z : Chart e R := slice se rfl
  have base : PushoutSquare (left L R) (right L R) (inc L) (inc R) :=
    vanKampen_cover L R (n.open_region.preimage continuous_subtype_val)
      (e.open_region.preimage continuous_subtype_val)
      (fun t => show t.val ∈ n.region ∪ e.region from bot ▸ t.prop)
      (x.hits_of_dense y s dense _ (fun _ => rfl))
      (x.hits_of_dense z s dense _ (fun _ => rfl))
  have := x.frame_equiv
  have := y.frame_equiv
  have := z.frame_equiv
  have := d.canonical.frame_equiv
  exact base.pullback (by rw [← pushGroupoids_comp, ← pushGroupoids_comp, sq]) _ _ _ _
    (x.frame_square y s i hi _ (fun _ => rfl))
    (x.frame_square z s j hj _ (fun _ => rfl))
    (y.frame_square d.canonical s u hu _ (fun _ => rfl))
    (z.frame_square d.canonical s v hv _ (fun _ => rfl))

end PatchFamily

lemma thin_diskAtlas {gust : Bool} (x : AtlasContexts diskAtlas gust) :
    Quiver.IsThin x.PathGroupoid := by
  have := AtlasContexts.slotProjection_diskAtlas x
  exact fun _ _ => ⟨fun _ _ => x.slotProjection.map_injective
    ((discretePresentation_discrete _).choose_spec.trans (discretePresentation_discrete _).choose_spec.symm)⟩

open Skein.CollaredCut

variable {l : A.withDisk.Label} (B : HeightCuts A l)

lemma thin_patchDiagram (r : CutScale) :
    Quiver.IsThin (B.patchDiagram.obj r).underlying.PathGroupoid :=
  thin_diskAtlas (B.diskSurfaceContexts r).underlying

variable (s : A.withDisk.Decomposable)

lemma patchInclusion_comp_inclusion (r : CutScale) :
    B.patchInclusion.app r ≫ (PatchFamily.full A.withDisk l).inclusion Topology.Prism.unit =
      (B.levelPatches r).inclusion Topology.Prism.unit :=
  PatchFamily.full_inclusion ▸ Category.comp_id _

theorem hits_patchInclusion (r : CutScale) :
    MeetsComponents (pushGroupoids s (B.patchInclusion.app r)).obj :=
  PatchFamily.hits_of_dense (g := B.levelPatches r) (g' := PatchFamily.full A.withDisk l)
    s (B.patchInclusion.app r) (B.patchInclusion_comp_inclusion r)
    (by rw [PatchFamily.full_region]; exact subset_univ _)
    (B.levelPatches_dense r)

theorem weave_final (r t : CutScale) (h : Disjoint (cuts r) (cuts t)) :
    ThinPushout
      (pushGroupoids s ((B.line r).app t))
      (pushGroupoids s ((B.refinementMap r).app t))
      (pushGroupoids s (B.patchInclusion.app r))
      (pushGroupoids s (B.patchInclusion.app t)) := by
  refine ⟨PatchFamily.weave_square
    (w := B.levelPatches ((merge r).obj t))
    (n := B.levelPatches r) (e := B.levelPatches t)
    (d := PatchFamily.full A.withDisk l)
    s ((B.line r).app t) ((B.refinementMap r).app t)
    (B.patchInclusion.app r) (B.patchInclusion.app t) (B.final_square r t)
    (B.patchDiagram_patchInclusion (first r t)) (B.patchDiagram_patchInclusion (second r t))
    (B.patchInclusion_comp_inclusion r) (B.patchInclusion_comp_inclusion t)
    ?_ ?_ (B.levelPatches_dense _),
    B.thin_patchDiagram _, B.thin_patchDiagram _, B.thin_patchDiagram _⟩
  · rw [PatchFamily.full_region, levelPatches_region, levelPatches_region,
      ← regularRegion_inter, disjoint_iff_inter_eq_empty.mp h, regularRegion_empty]
  · rw [levelPatches_region, levelPatches_region, levelPatches_region, merge_cuts,
        regularRegion_union]

theorem weave_refinementMap (r : CutScale) {t t' : CutScale}
    (a : t ⟶ t') (h : Disjoint (cuts r) (cuts t)) :
    ThinPushout
      (pushGroupoids s (B.patchDiagram.map ((merge r).map a)))
      (pushGroupoids s ((B.refinementMap r).app t))
      (pushGroupoids s ((B.refinementMap r).app t'))
      (pushGroupoids s (B.patchDiagram.map a)) := by
  refine ⟨PatchFamily.weave_square
    (w := B.levelPatches ((merge r).obj t))
    (n := B.levelPatches ((merge r).obj t'))
    (e := B.levelPatches t)
    (d := B.levelPatches t')
    s _ _ _ _ ((B.refinementMap r).naturality a)
    (B.patchDiagram_patchInclusion ((merge r).map a)) (B.patchDiagram_patchInclusion (second r t))
    (B.patchDiagram_patchInclusion (second r t')) (B.patchDiagram_patchInclusion a)
    ?_ ?_ (B.levelPatches_dense _),
    B.thin_patchDiagram _, B.thin_patchDiagram _, B.thin_patchDiagram _⟩
  · rw [levelPatches_region, levelPatches_region, levelPatches_region,
      ← regularRegion_inter, merge_cuts, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp h, empty_union,
      inter_eq_self_of_subset_left a.subset]
  · rw [levelPatches_region, levelPatches_region, levelPatches_region,
      ← regularRegion_union, merge_cuts, merge_cuts, union_assoc,
      union_eq_self_of_subset_left a.subset]

end HeightCuts
end Holonomy

end

end OAI.Geometry.ExoticSphere

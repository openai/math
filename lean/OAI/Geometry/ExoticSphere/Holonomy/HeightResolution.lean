import OAI.CategoryTheory.DG.PrismWeights
import OAI.Geometry.ExoticSphere.Holonomy.ConnectedOperations
import OAI.Geometry.ExoticSphere.Holonomy.PatchGroupoids
import OAI.Geometry.Skein.CollaredCut.LocalTests

/-!
The diagram of disk patches avoiding height levels recovers the extended surface diagram by a
colimit.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

namespace HeightCuts

open _root_.CategoryTheory _root_.CategoryTheory.Prod OAI.CategoryTheory.DG Opposite AtlasContexts

/-- Unit × variable prism. -/
abbrev span (P : Topology.Prism) := Topology.Prism.unit.prod P

/-- Arrow on spans. -/
abbrev cross {Q P : Topology.Prism} (r : Q ⟶ P) : span Q ⟶ span P :=
  Topology.Prism.prodMap (𝟙 Topology.Prism.unit) r

variable {A : Atlas} {l : A.withDisk.Label} {P Q : Topology.Prism}

/-- With variable prism P, action on an arrow. -/
abbrev addPrism (P : Topology.Prism) {x y : ActiveContexts A} (f : x ⟶ y) :=
  (contextEnvironment A).action.map (f ×ₘ 𝟙 (op P))

lemma add_comp (P : Topology.Prism) {x y z : ActiveContexts A} (f : x ⟶ y) (d : y ⟶ z) :
    addPrism P (f ≫ d) = addPrism P f ≫ addPrism P d := by
  unfold addPrism
  rw [← (contextEnvironment A).action.map_comp]
  congr 1

/-- Panel weight at x. -/
abbrev diskWeight (x : ActiveContexts diskAtlas) (g : PatchFamily A.withDisk l) :=
  (contextEnvironment A.withDisk).weight ((DiskInclusion A).obj x)
    (g.patchContexts Topology.Prism.unit)

abbrev MapToPatches (x : ActiveContexts diskAtlas) (g : PatchFamily A.withDisk l)
    (P : Topology.Prism) :=
  (DiskInclusion A).obj x ⟶ g.patchContexts (span P)

abbrev MapToSurface (x : ActiveContexts diskAtlas) (A : Atlas) (l : A.withDisk.Label)
    (P : Topology.Prism) :=
  (DiskInclusion A).obj x ⟶ surfaceContext A.withDisk l (span P)

variable {x : ActiveContexts diskAtlas} {g g' : PatchFamily A.withDisk l}

lemma connected_diskInclusion (x : ActiveContexts diskAtlas) (i : Slots ((DiskInclusion A).obj x)) :
    ConnectedSpace (atlasContextsProductChart _ i).surface.X := by
  let := pathConnected_disk
  exact inferInstanceAs (ConnectedSpace Disk.X)

def includePatches (f : MapToPatches x g P) : MapToSurface x A l P :=
  f ≫ g.inclusion _

lemma includePatches_injective : Injective (includePatches (x := x) (g := g) (P := P)) :=
  fun _ _ e => g.inclusion_mono (fun i => (connected_diskInclusion x i).toNonempty) e

lemma includePatches_image (k : MapToSurface x A l P) :
    (∃ f : MapToPatches x g P, includePatches f = k) ↔
    ∀ i p z, (atlasContextsEmbeddingFamily k i).base p z ∈ g.region :=
  ⟨by rintro ⟨f, rfl⟩; exact g.in_region f, g.inclusion_wireTransport (connected_diskInclusion x) k⟩

abbrev slotEmbedding (f : MapToPatches x g P) (i : Slots x) :
    EmbeddingFamily (span P) disk (A.withDisk.productChart l) :=
  atlasContextsEmbeddingFamily (includePatches f) i

abbrev route (f : MapToPatches x g P) : span P ⟶ x.underlying.prism :=
  AtlasContexts.path (includePatches f).underlying

lemma mapToPatches_ext {f k : MapToPatches x g P} (e : HeightCuts.route f = HeightCuts.route k)
    (h : ∀ i, slotEmbedding f i = slotEmbedding k i) :
    f = k :=
  includePatches_injective (surfaceContext_ext e h)

lemma slotEmbedding_region (f : MapToPatches x g P) (i p z) :
    (slotEmbedding f i).base p z ∈ g.region :=
  g.in_region f i p z

/-! Behavior under restriction. -/

abbrev turn (f : MapToPatches x g P) (r : Q ⟶ P) : MapToPatches x g Q :=
  (diskWeight x g).map r.op f

lemma includePatches_turn (f : MapToPatches x g P) (r : Q ⟶ P) :
    includePatches (HeightCuts.turn f r) =
      includePatches f ≫ ((contextEnvironment A.withDisk).rays (singleSurface A l)).map r.op := by
  change (f ≫ (contextEnvironment A.withDisk).action.map
      (𝟙 (g.patchContexts Topology.Prism.unit) ×ₘ r.op)) ≫ addPrism Q
    (g.inclusion Topology.Prism.unit) =
    (f ≫ addPrism P (g.inclusion Topology.Prism.unit)) ≫ (contextEnvironment A.withDisk).action.map (𝟙 (singleSurface A l) ×ₘ r.op)
  rw [Category.assoc, Category.assoc]
  unfold addPrism
  rw [← (contextEnvironment A.withDisk).action.map_comp,
      ← (contextEnvironment A.withDisk).action.map_comp]
  congr 2
  exact CategoryTheory.Prod.hom_ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma route_turn (f : MapToPatches x g P) (r : Q ⟶ P) :
    HeightCuts.route (HeightCuts.turn f r) = cross r ≫ HeightCuts.route f := by
  unfold HeightCuts.route
  rw [includePatches_turn]
  rfl

lemma slotEmbedding_turn (f : MapToPatches x g P) (r : Q ⟶ P) (i) :
    slotEmbedding (HeightCuts.turn f r) i = (slotEmbedding f i).pull (cross r) := by
  unfold slotEmbedding
  rw [includePatches_turn,
    atlasContextsEmbeddingFamily_comp (P := span Q) _ _ (hits_surfaceContext (includePatches f) i)]
  exact EmbeddingFamily.compose_refl _

lemma includePatches_compare (a : g.patchContexts Topology.Prism.unit ⟶
      g'.patchContexts Topology.Prism.unit)
    (w : a ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit)
    (f : MapToPatches x g P) :
    includePatches (g := g') (f ≫ addPrism P a) = includePatches f := by
  change (f ≫ addPrism P a) ≫ addPrism P (g'.inclusion Topology.Prism.unit) = f ≫
    addPrism P (g.inclusion Topology.Prism.unit)
  exact (Category.assoc ..).trans (congrArg (f ≫ ·)
    ((add_comp P a _).symm.trans (congrArg (addPrism P) w)))

lemma compare_injective
    (a : g.patchContexts Topology.Prism.unit ⟶ g'.patchContexts Topology.Prism.unit)
    (w : a ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit) :
    Injective (fun f : MapToPatches x g P => f ≫ addPrism P a) := by
  intro f k e
  apply includePatches_injective
  dsimp only at e
  rw [← includePatches_compare a w, ← includePatches_compare a w k, e]

lemma compare_image
    (a : g.patchContexts Topology.Prism.unit ⟶ g'.patchContexts Topology.Prism.unit)
    (w : a ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit)
    (k : MapToPatches x g' P) :
    (∃ f : MapToPatches x g P, f ≫ addPrism P a = k) ↔
    ∀ i p z, (slotEmbedding k i).base p z ∈ g.region := by
  change _ ↔ ∀ i p z, (atlasContextsEmbeddingFamily (includePatches k) i).base p z ∈ g.region
  rw [← includePatches_image]
  refine exists_congr fun f => ?_
  rw [← includePatches_compare a w]
  exact includePatches_injective.eq_iff.symm

variable (B : HeightCuts A l)

def evaluationOnPatches (x : ActiveContexts diskAtlas) (g : PatchFamily A.withDisk l) :
    Skein.CollaredCut.LevelTest (diskWeight x g) where
  ok t {P} f :=
    ∀ i p z, B.decomposition.height ((slotEmbedding (g := g) (x := x) (P := P) f i).base p z) ≠ (B.mark t).val
  map {P Q} r {t f} h := by
    intro i p z
    rw [show (diskWeight x g).map r.op f = HeightCuts.turn _ r from rfl, slotEmbedding_turn]
    exact h i _ z

lemma exists_lift_iff_passesAll
    (a : g.patchContexts Topology.Prism.unit ⟶ g'.patchContexts Topology.Prism.unit)
    (w : a ≫ g'.inclusion Topology.Prism.unit = g.inclusion Topology.Prism.unit)
    (U : Set Band) (h : g.region = g'.region ∩ B.regularRegion U)
    (k : MapToPatches x g' P) :
    (∃ f : MapToPatches x g P, f ≫ addPrism P a = k) ↔
    (B.evaluationOnPatches x g').PassesAll U k := by
  rw [compare_image a w, h]
  exact ⟨fun c _ ht i p z => (B.mem_regularRegion ..).mp (c i p z).2 _ ht,
    fun c i p z => ⟨slotEmbedding_region k i p z, (B.mem_regularRegion ..).mpr
      (fun _ ht => c _ ht i p z)⟩⟩

/-! `Deformation` from a disk deformation. -/

lemma exists_trim (f : MapToPatches x g P) (b : EmbeddingFamily (span P) disk disk)
    (h : b.flip = false) :
    ∃ k : MapToPatches x g P,
      HeightCuts.route k = HeightCuts.route f ∧
      ∀ i, slotEmbedding k i = b.comp (slotEmbedding f i) := by
  let m : MapToSurface x A l P :=
    surfaceMorphism (x := (DiskInclusion A).obj x) (HeightCuts.route (x := x) f)
    (fun i => b.comp (slotEmbedding (x := x) f i))
    (fun _ _ ne => (atlasContextsEmbeddingFamily_apart (includePatches (x := x) f) ne).before b b)
    (fun i => by
      change (b.flip ^^ (atlasContextsEmbeddingFamily (includePatches (x := x) f) i).flip) = false
      rw [atlasContextsEmbeddingFamily_flip, h, Bool.xor_false])
  obtain ⟨k, e⟩ := (includePatches_image (g := g) m).mpr
    (fun i p z => slotEmbedding_region (x := x) f i p (b.base p z))
  refine ⟨k, ?_, fun i => ?_⟩
  · unfold HeightCuts.route
    rw [e]; rfl
  · unfold slotEmbedding
    rw [e]; rfl

/-- A deformation of the disk. -/
structure DiskDeformation where
  T : Topology.Prism
  start : T
  stop : T
  embeddingFamily : EmbeddingFamily T disk disk
  flip : embeddingFamily.flip = false
  begins : embeddingFamily.embedding start = (EmbeddingFamily.refl T disk).embedding start

namespace DiskDeformation

variable (d : DiskDeformation)

def stretch (f : MapToPatches x g P) : MapToPatches x g (P.prod d.T) :=
  (exists_trim (HeightCuts.turn f (Topology.Prism.fst P d.T))
    (d.embeddingFamily.pull (Topology.Prism.snd .. ≫ Topology.Prism.snd ..)) d.flip).choose

lemma route_stretch (f : MapToPatches x g P) :
    HeightCuts.route (d.stretch f) = cross (Topology.Prism.fst P d.T) ≫ HeightCuts.route f :=
  (exists_trim (HeightCuts.turn f (Topology.Prism.fst P d.T))
    (d.embeddingFamily.pull (Topology.Prism.snd .. ≫ Topology.Prism.snd ..)) d.flip).choose_spec.1.trans (route_turn ..)

lemma slotEmbedding_stretch (f : MapToPatches x g P) (i) :
    slotEmbedding (d.stretch f) i =
      (d.embeddingFamily.pull (Topology.Prism.snd .. ≫ Topology.Prism.snd ..)).comp
        ((slotEmbedding f i).pull (cross (Topology.Prism.fst P d.T))) := by
  rw [← slotEmbedding_turn]
  exact (exists_trim (HeightCuts.turn f (Topology.Prism.fst P d.T))
    (d.embeddingFamily.pull (Topology.Prism.snd .. ≫ Topology.Prism.snd ..)) d.flip).choose_spec.2 _

lemma natural (f : MapToPatches x g P) (r : Q ⟶ P) :
    HeightCuts.turn (d.stretch f) (Topology.Prism.prodMap r (𝟙 d.T)) =
      d.stretch (HeightCuts.turn f r) := by
  apply mapToPatches_ext
  · rw [route_turn, route_stretch, route_stretch, route_turn]
    rfl
  · intro i
    rw [slotEmbedding_turn, slotEmbedding_stretch, slotEmbedding_stretch, slotEmbedding_turn]
    rfl

lemma start_at (f : MapToPatches x g P) :
    HeightCuts.turn (d.stretch f) (Topology.Prism.onLeft P d.start) = f := by
  apply mapToPatches_ext
  · rw [route_turn, route_stretch]
    rfl
  · intro i
    rw [slotEmbedding_turn, slotEmbedding_stretch]
    apply EmbeddingFamily.ext
    intro p
    change (d.embeddingFamily.embedding d.start).comp _ = _
    rw [d.begins]
    exact FiberEmbedding.refl_compose _

def deformation (d : DiskDeformation) (B : HeightCuts A l) (x : ActiveContexts diskAtlas)
    (g : PatchFamily A.withDisk l) :
    (B.evaluationOnPatches x g).Deformation where
  T := d.T
  s := d.start
  t := d.stop
  deform := d.stretch
  natural r f := d.natural f r
  start f := d.start_at f
  keep h := by
    intro i p z
    rw [slotEmbedding_stretch]
    exact h i _ _

abbrev threshold (f : MapToPatches x g P) : MapToPatches x g P :=
  HeightCuts.turn (d.stretch f) (Topology.Prism.onLeft P d.stop)

lemma finish_base (f : MapToPatches x g P) (i p z) :
    (slotEmbedding (d.threshold f) i).base p z =
      (slotEmbedding f i).base p (d.embeddingFamily.base d.stop z) := by
  rw [threshold, slotEmbedding_turn, slotEmbedding_stretch]
  rfl

end DiskDeformation

variable {U : Set Band}

/-- Each prism point admits a level avoided near it and any chosen disk center. -/
lemma local_level (h : U.Infinite) (f : MapToPatches x g P)
    (p₀ : P) (z₀ : Disk.X) :
    ∃ t V W, t ∈ U ∧ IsOpen V ∧ p₀ ∈ V ∧ W ∈ 𝓝 z₀ ∧
      ∀ (i : Slots x) (p : span P), Topology.Prism.right p ∈ V →
        ∀ z ∈ W, B.decomposition.height ((slotEmbedding f i).base p z) ≠ (B.mark t).val := by
  have hi : ((fun t => (B.mark t).val) '' U).Infinite :=
    h.image (Subtype.val_injective.comp B.mark.injective).injOn
  let a := Topology.Prism.onRight Topology.Prism.unit.point P
  let y (i : Slots x) (w : P × Disk.X) :=
    B.decomposition.height ((slotEmbedding f i).base (a w.1) w.2)
  have c (i) : Continuous (y i) :=
    B.decomposition.continuous.comp ((slotEmbedding f i).base_ct.comp
      (((prism_ct a).comp continuous_fst).prodMk continuous_snd))
  obtain ⟨_, ⟨t, m, rfl⟩, n⟩ := hi.exists_notMem_finite
    (finite_range fun i => y i (p₀, z₀))
  obtain ⟨V, W, hV, hW, v, w, k⟩ := isOpen_prod_iff.mp
    (isOpen_iInter_of_finite (fun i =>
      isOpen_ne_fun (c i) (continuous_const (y := (B.mark t).val))))
    p₀ z₀ (mem_iInter.mpr (fun i e => n ⟨i, e⟩))

  refine ⟨t, V, W, m, hV, v, hW.mem_nhds w, fun i p hp z hz => ?_⟩
  have e : a (Topology.Prism.right p) = p := by
    change Topology.Prism.pair Topology.Prism.unit.point _ = _
    rw [show Topology.Prism.unit.point = Topology.Prism.left p from Subsingleton.elim ..]
    rfl
  rw [← e]
  exact mem_iInter.mp (k (show (Topology.Prism.right p, z) ∈ V ×ˢ W from ⟨hp, hz⟩)) i

structure DiskContractions where
  K : Type
  d : K → DiskDeformation
  net : Filter K
  ne : net.NeBot
  z : Disk.X
  small : ∀ W ∈ 𝓝 z, ∀ᶠ k in net, ∀ y, (d k).embeddingFamily.base (d k).stop y ∈ W

lemma eventually_locallyPasses (h : U.Infinite) (f : MapToPatches x g P) (r : DiskContractions) :
    ∀ᶠ k in r.net, (B.evaluationOnPatches x g).LocallyPasses U ((r.d k).threshold f) := by
  choose t V W m o v n hv using fun p => B.local_level h f p r.z
  let : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  obtain ⟨E, hE⟩ := isCompact_univ.elim_finite_subcover V o
    (fun p _ => mem_iUnion.mpr ⟨p, v p⟩)
  refine ((eventually_all_finset E).mpr
    (fun p _ => r.small _ (n p))).mono (fun k hk p => ?_)
  obtain ⟨p', ep', vp'⟩ := mem_iUnion₂.mp (hE (mem_univ p))
  refine ⟨_, o p', vp', fun Q a ha => ⟨_, m p', fun i q z => ?_⟩⟩

  change B.decomposition.height ((slotEmbedding (HeightCuts.turn ((r.d k).threshold f) a) i).base q
      z) ≠ _
  rw [slotEmbedding_turn]
  change B.decomposition.height ((slotEmbedding ((r.d k).threshold f) i).base (cross a q) z) ≠ _
  rw [DiskDeformation.finish_base]
  exact hv p' i _ (ha (mem_range_self (Topology.Prism.right q))) _ (hk p' ep' z)

lemma shrinks (h : U.Infinite) (r : DiskContractions) :
    Topology.PrismDescent.ShrinksIntoImage ((B.evaluationOnPatches x g).paramProjIn U) := by
  have := r.ne
  exact (B.evaluationOnPatches x g).shrinks (L := r.net)
    (fun k => (r.d k).deformation B x g) (fun _ f => B.eventually_locallyPasses h f r)

end HeightCuts

/-! Density for the scale diagrams from a bridged surface. -/

namespace HeightCuts

section Narrow

open DiskEmbeddings

lemma diskDeformation (a : Radius) :
    ∃ d : DiskDeformation, d.embeddingFamily.base d.stop = (scaling a).f := by
  let q : DirectEmbedding disk disk := ⟨FiberEmbedding.straight (scaling a), rfl⟩
  obtain ⟨f, h, k, hf⟩ := directEmbedding_smoothFamilyOn (DirectEmbedding.refl _) q
  exact ⟨⟨Topology.Prism.interval, 0, 1, SmoothFamilyOn.embeddingFamily hf, rfl,
    congrArg DirectEmbedding.toFiberEmbedding h⟩, congrArg (fun p => p.toFiberEmbedding.base) k⟩

def diskContractions : DiskContractions where
  K := Radius
  d a := (diskDeformation a).choose
  net := atBot
  ne := by
    have : Nonempty Radius := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
    exact inferInstance
  z := (0, 0)
  small := by
    intro W h
    obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp
      (show W ∈ 𝓝 ((0, 0) : Band × Band) from h)
    let a : Radius := ⟨min (r/2) 1, by positivity, min_le_right ..⟩
    refine (eventually_le_atBot a).mono (fun b k y => ?_)
    rw [(diskDeformation b).choose_spec]
    have lt : b.val < r :=
      (show b.val ≤ a.val from k).trans_lt
        ((min_le_left ..).trans_lt (by linarith))
    exact s ((dist_scale_le (rad b) y).trans_lt lt)

end Narrow

open _root_.CategoryTheory Limits OAI.CategoryTheory.DG

universe u v

variable {C : Type u} [Category.{v} C]
  {I J : Type} [SmallCategory I] [SmallCategory J]

local notation "k[" j "]" => Functor.obj (Functor.const _) j

/-- Send a cocone under a functor with explicit legs. -/
def send (Y : J ⥤ C) {L : I ⥤ J} {z : J} (f : L ⟶ k[z]) :
    L ⋙ Y ⟶ k[Y.obj z] where
  app i := Y.map (f.app i)
  naturality i j a := by
    change Y.map (L.map a) ≫ _ = _ ≫ 𝟙 _
    have h : L.map a ≫ f.app j = f.app i :=
      (f.naturality a).trans (Category.comp_id _)
    rw [← Y.map_comp, h, Category.comp_id]

variable [Relative C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] [HasPresheafModels C]

namespace Density

open Skein.CollaredCut (paramProj ParamIndex)

abbrev Pt := Discrete Unit

abbrev pt : Pt := ⟨()⟩

abbrev surfaceContextLeg (m : PrismAction J) (x : J) {L : I ⥤ J} {z : J} (f : L ⟶ k[z]) :
    m.pullWeight x L ⟶ paramProj I ⋙ m.weight x z :=
  m.weightMap (r := k[z]) x k[pt] f

lemma project (W : Topology.Prismᵒᵖ ⥤ Type) :
    DiscreteHocolimEquiv (Y := W) (paramProj Pt) (𝟙 _) :=
  .of_preservesHocolim _ (.of_adjunction
    (CategoryTheory.prod.leftUnitorEquivalence Topology.Prismᵒᵖ).symm.toAdjunction _)

lemma isCocone_of_matches {m : PrismAction J} {x : J} {L : I ⥤ J} {z : J} {f : L ⟶ k[z]}
    (h : DiscreteHocolimEquiv (Y := m.weight x z) (paramProj I) (surfaceContextLeg m x f)) :
    m.WeightTest (r := k[z]) x k[pt] f :=
  ((project (m.weight x z)).before_iff (((Functor.const I).obj pt).prod (𝟭 _))
      (surfaceContextLeg m x f)).mp h

/-- Colimit density criterion for a `ReflectedLan`. -/
lemma colimit {K : Type} [SmallCategory K] {X : K ⥤ C}
    {m : PrismAction J} {u : K ⥤ J} {Y : J ⥤ C} {e : DerivedHom X (u ⋙ Y)}
    (he : m.ReflectedLan u e) {L : I ⥤ J} {z : J} (f : L ⟶ k[z])
    (h : ∀ i, DiscreteHocolimEquiv (Y := m.weight (u.obj i) z) (paramProj I)
      (surfaceContextLeg m (u.obj i) f)) :
    IsHocolim (ho (send Y f)) := by
  have k := he.computes (k := k[pt]) (r := k[z]) f (fun i => isCocone_of_matches (h i))
  unfold ComputesOn at k
  let t : IsTerminal pt := IsTerminal.ofUniqueHom
    (fun i => eqToHom (Subsingleton.elim i pt)) (fun _ _ => Subsingleton.elim ..)
  have c : IsHocolim (ho (Functor.constComp Pt z Y).hom) := by
    rw [isHocolim_tip_iff t]
    have := (WeakEq.iso (Functor.constComp Pt z Y).hom).isIso
    exact HoAction.isIso _ _
  have r := k.cocone c

  have w : Functor.whiskerRight f Y ≫ (Functor.constComp I z Y).hom = send Y f := by
    ext; exact Category.comp_id _
  rw [← w, ho_comp]
  erw [res_ho] at r
  exact r

open Skein.CollaredCut (LevelTest FiniteLevelSets)
open Opposite OAI.Topology.PrismDescent

lemma match_trial {X : Plots} (D : LevelTest X) {U : Set Band} (p : FiniteLevelSets U I)
    (hm : DiscreteHocolimEquiv (Y := X) (paramProj I) (D.aug p))
    {M : ParamIndex I ⥤ Type} (e : M ⟶ paramProj I ⋙ X)
    (h : ∀ i (P : Topology.Prism),
      Injective (e.app (i, op P)) ∧
      ∀ x, (∃ y, e.app (i, op P) y = x) ↔ D.PassesAll (p.set i) x) :
    DiscreteHocolimEquiv (Y := X) (paramProj I) e := by
  let r : M ⟶ D.testDiagram p := {
    app j := ↾fun y => ⟨e.app j y, ((h j.1 j.2.unop).2 _).mp ⟨_, rfl⟩⟩
    naturality _ _ a := ConcreteCategory.hom_ext _ _ fun y =>
      Subtype.ext (ConcreteCategory.congr_hom (e.naturality a) y)
  }
  have hi (j) : IsIso (r.app j) := by
    obtain ⟨inj, surj⟩ := h j.1 j.2.unop
    refine (isIso_iff_bijective _).mpr
      ⟨fun _ _ k => inj (congrArg Subtype.val k), fun x => ?_⟩
    obtain ⟨y, k⟩ := (surj _).mpr x.prop
    exact ⟨y, Subtype.ext k⟩
  have := NatIso.isIso_of_isIso_app r
  exact DiscreteHocolimEquiv.trans (Resolves.iso r) hm

end Density

open Skein.CollaredCut (CutScale ScalesIn FiniteLevelSets paramProj)
open Density (surfaceContextLeg)
open Opposite

variable {A : Atlas} {l : A.withDisk.Label} (B : HeightCuts A l)

inductive RestrictsImage (B : HeightCuts A l) (g : PatchFamily A.withDisk l) (U : Set Band) :
    {y : ActiveContexts A.withDisk} → (y ⟶ g.patchContexts Topology.Prism.unit) → Prop where
  | chartFamily (p : PatchFamily A.withDisk l) (a : p.patchContexts Topology.Prism.unit ⟶ g.patchContexts Topology.Prism.unit)
      (w : a ≫ g.inclusion Topology.Prism.unit = p.inclusion Topology.Prism.unit)
      (h : p.region = g.region ∩ B.regularRegion U) :
      RestrictsImage B g U a

lemma RestrictsImage.compare {B : HeightCuts A l} {g : PatchFamily A.withDisk l} {U : Set Band}
    {y : ActiveContexts A.withDisk} {a : y ⟶ g.patchContexts Topology.Prism.unit}
      (h : RestrictsImage B g U a)
    (x : ActiveContexts diskAtlas) (P : Topology.Prism) :
    (let k := fun f : (DiskInclusion A).obj x ⟶ ((contextEnvironment A.withDisk).rays y).obj (op P) =>
       f ≫ addPrism P a
     Injective k ∧ ∀ b, (∃ f, k f = b) ↔ (B.evaluationOnPatches x g).PassesAll U (P := P) b) := by
  cases h with
  | chartFamily p a w h =>
    exact ⟨compare_injective a w, exists_lift_iff_passesAll B a w U h⟩

/-- The hypothesis for density. In particular applies to `ExtendedFromDisk` Y by taking its own
restriction. -/
def ExtendsFromDisk (A : Atlas) {D : Type u} [Category.{v} D] [Relative D]
    (Y : ActiveContexts A.withDisk ⥤ D) : Prop :=
  ∃ (X : ActiveContexts diskAtlas ⥤ D) (e : DerivedHom X (DiskInclusion A ⋙ Y)),
    (contextEnvironment A.withDisk).ReflectedLan (DiskInclusion A) (Y := Y) e

lemma extendsFromDisk {D : Type u} [Category.{v} D] [Relative D]
    {Y : ActiveContexts A.withDisk ⥤ D} (w : ExtendedFromDisk A Y) :
    ExtendsFromDisk A Y :=
  ⟨_, _, w⟩

variable [Topology.PrismDescent.Descent] {U : Set Band} [Quiver.IsThin I]
  {Y : ActiveContexts A.withDisk ⥤ C}

theorem colimit (hU : U.Infinite) (p : FiniteLevelSets U I) (g : PatchFamily A.withDisk l)
    {L : I ⥤ ActiveContexts A.withDisk} (f : L ⟶ k[g.patchContexts Topology.Prism.unit])
    (h : ∀ i, RestrictsImage B g (p.set i) (f.app i))
    (hY : ExtendsFromDisk A Y) :
    IsHocolim (ho (send Y f)) := by
  obtain ⟨X, e, he⟩ := hY
  exact Density.colimit he f (fun x =>
    Density.match_trial (B.evaluationOnPatches x g) p
      ((B.evaluationOnPatches x g).resolve p (B.shrinks hU diskContractions))
      (surfaceContextLeg (contextEnvironment A.withDisk) ((DiskInclusion A).obj x) f)
      (fun i P => (h i).compare x P))

omit [Topology.PrismDescent.Descent] in
lemma restrictsImage_patchInclusion (r : CutScale) :
    RestrictsImage B (PatchFamily.full A.withDisk l) (cuts r) (B.patchInclusion.app r) :=
  .chartFamily (g := PatchFamily.full A.withDisk l) (B.levelPatches r) (B.patchInclusion.app r)
    (PatchFamily.full_inclusion ▸ Category.comp_id (B.patchInclusion.app r))
    (by rw [PatchFamily.full_region, univ_inter, levelPatches_region])

omit [Topology.PrismDescent.Descent] in
lemma restrictsImage_line (r t : CutScale) :
    RestrictsImage B (B.levelPatches r) (cuts t) ((B.line r).app t) :=
  .chartFamily (B.levelPatches ((merge r).obj t)) ((B.line r).app t)
    (B.patchDiagram_patchInclusion (first r t))
    (by rw [levelPatches_region, levelPatches_region, merge_cuts, regularRegion_union])

theorem colimit_patchInclusion_sub (hY : ExtendsFromDisk A Y) (hU : U.Infinite) :
    IsHocolim (ho (Functor.whiskerLeft (ScalesIn.incl U) (send Y B.patchInclusion))) :=
  B.colimit hU (ScalesIn.finiteLevelSets U) (PatchFamily.full A.withDisk l)
    (Functor.whiskerLeft (ScalesIn.incl U) B.patchInclusion)
    (fun r => B.restrictsImage_patchInclusion r.cutScale) hY

theorem colimit_line_sub (hY : ExtendsFromDisk A Y) (hU : U.Infinite) (r : CutScale) :
    IsHocolim (ho (Functor.whiskerLeft (ScalesIn.incl U) (send Y (B.line r)))) :=
  B.colimit hU (ScalesIn.finiteLevelSets U) (B.levelPatches r)
    (Functor.whiskerLeft (ScalesIn.incl U) (B.line r))
    (fun t => B.restrictsImage_line r t.cutScale) hY

omit [Topology.PrismDescent.Descent] in
lemma infinite_band : (univ : Set Band).Infinite := by
  have : Infinite Band := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).to_subtype
  exact infinite_univ

theorem colimit_patchInclusion (hY : ExtendsFromDisk A Y) :
    IsHocolim (ho (send Y B.patchInclusion)) :=
  B.colimit infinite_band CutScale.finiteLevelSets (PatchFamily.full A.withDisk l)
    B.patchInclusion B.restrictsImage_patchInclusion hY

end HeightCuts
end Holonomy

end

end OAI.Geometry.ExoticSphere

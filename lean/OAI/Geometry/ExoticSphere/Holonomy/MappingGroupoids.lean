import OAI.Geometry.ExoticSphere.Holonomy.AtlasContexts
import OAI.Geometry.Skein.WeightedSamples

/-!
Evaluation relates the fundamental groupoid of a space of sections over a prism to the groupoid of
the surface. Placements can be lifted through disjoint patches.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory
open Skein.Cylinder OAI.CategoryTheory.DG
open Set Function
open scoped _root_.Topology ContinuousMap

/-! `MappingGroupoid P X` is the fundamental groupoid of the section space C(P,X). -/

set_option backward.isDefEq.respectTransparency false
variable {P Q R : Topology.Prism}

abbrev MappingGroupoid (P : Topology.Prism) (X : Type) [TopologicalSpace X] :=
  FundamentalGroupoid C(P, X)

lemma prism_ct (f : P ⟶ Q) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => Skein.WeightedTangle.tendsto_prismMap f _

local instance (P : Topology.Prism) : CompactSpace P :=
  isCompact_iff_compactSpace.mp P.cell.compact

lemma prism_blend (x : P) :
    Continuous (fun z : unitInterval × P => Topology.Prism.interpolation x z.2 z.1) := by
  have k : Continuous (fun z : unitInterval × P =>
      Topology.Prism.triple x z.2 z.1) :=
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  exact (prism_ct (Topology.Prism.interpolator P).map).comp k

namespace MappingGroupoid
variable (P) (X : Type) [TopologicalSpace X]

def constantMap : C(X, C(P, X)) :=
  ContinuousMap.curry ⟨_, continuous_fst⟩

def constantFunctor : FundamentalGroupoid X ⥤ MappingGroupoid P X :=
  FundamentalGroupoid.map (constantMap P X)

variable {P}

def eval (p : P) : C(C(P, X), X) := ⟨_, continuous_eval_const p⟩

def evaluation (p : P) : MappingGroupoid P X ⥤ FundamentalGroupoid X :=
  FundamentalGroupoid.map (eval X p)

lemma constantFunctor_evaluation (p : P) : constantFunctor P X ⋙ evaluation X p = 𝟭 _ := by
  unfold constantFunctor evaluation
  rw [← FundamentalGroupoid.map_comp]
  exact FundamentalGroupoid.map_id

def evaluationEquiv (p : P) : C(P, X) ≃ₕ X where
  toFun := eval X p
  invFun := constantMap P X
  right_inv := .refl _
  left_inv := by
    let v : C((unitInterval × C(P, X)) × P, X) :=
      ⟨_, continuous_fst.snd.eval ((prism_blend p).comp (continuous_fst.fst.prodMk continuous_snd))⟩
    refine ⟨⟨v.curry, fun f => ?_, fun f => ?_⟩⟩
    · ext q
      exact congrArg f (Topology.Prism.interpolation_zero p q)
    · ext q
      exact congrArg f (Topology.Prism.interpolation_one p q)

instance instRun (p : P) : (evaluation X p).IsEquivalence := by
  exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      (evaluationEquiv X p)).isEquivalence_functor

instance instLevel : (constantFunctor P X).IsEquivalence := by
  exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (evaluationEquiv X P.point)).isEquivalence_inverse

lemma point_evaluation (p : Topology.Prism.unit) :
    evaluation X p ⋙ constantFunctor Topology.Prism.unit X = 𝟭 _ := by
  unfold constantFunctor evaluation
  rw [← FundamentalGroupoid.map_comp]
  have e : (constantMap Topology.Prism.unit X).comp (eval X p) = ContinuousMap.id _ := by
    ext f q
    exact congrArg f (Topology.Prism.unit_eq p q)
  rw [e, FundamentalGroupoid.map_id]

/-- Restrict all sections. -/
def reparam (f : Q ⟶ P) : C(C(P, X), C(Q, X)) :=
  ContinuousMap.curry ⟨_, continuous_fst.eval ((prism_ct f).comp continuous_snd)⟩

def reparametrize (f : Q ⟶ P) : MappingGroupoid P X ⥤ MappingGroupoid Q X :=
  FundamentalGroupoid.map (reparam X f)

lemma reparametrize_evaluation (f : Q ⟶ P) (q : Q) :
    reparametrize X f ⋙ evaluation X q = evaluation X (f q) :=
  (FundamentalGroupoid.map_comp _ _).symm

lemma constantFunctor_reparametrize (f : Q ⟶ P) :
    constantFunctor P X ⋙ reparametrize X f = constantFunctor Q X :=
  (FundamentalGroupoid.map_comp _ _).symm

instance (f : Q ⟶ P) : (reparametrize X f).IsEquivalence := by
  have : (constantFunctor P X ⋙ reparametrize X f).IsEquivalence := by rw [constantFunctor_reparametrize]; infer_instance
  exact Functor.isEquivalence_of_comp_left (constantFunctor P X) _

/-- Along any path, natural evaluation-to-evaluation. -/
def pathNatIso {p q : P} (g : Path p q) : evaluation X p ⟶ evaluation X q :=
  FundamentalGroupoidFunctor.homotopicMapsNatIso
    (show (eval X p).Homotopy (eval X q) from
      ⟨⟨_, continuous_snd.eval (g.continuous.comp continuous_fst)⟩,
        fun f => congrArg f g.source, fun f => congrArg f g.target⟩)

end MappingGroupoid

abbrev SurfacePathGroupoid (P : Topology.Prism) (F : ProductChart) := MappingGroupoid P F.surface.X

variable {F G H : ProductChart}
namespace EmbeddingFamily

lemma smooth_place_ct (b : EmbeddingFamily P F G) :
    Continuous (fun z : P × (total F.surface).X => (b.embedding z.1).place.f z.2) :=
  continuous_iff_continuousAt.mpr fun z => (b.smooth.piecewiseSmoothAt z.1 z.2).tendsto

lemma base_ct (b : EmbeddingFamily P F G) :
    Continuous (fun z : P × F.surface.X => b.base z.1 z.2) := by
  have e : (fun z : P × F.surface.X => b.base z.1 z.2) =
      (fun z => ((b.embedding z.1).place.f (1, z.2)).2) :=
    funext fun _ => (FiberEmbedding.base_eq ..).symm
  rw [e]
  exact (b.smooth_place_ct.comp (continuous_fst.prodMk
    (continuous_const.prodMk continuous_snd))).snd

def parameterMap (b : EmbeddingFamily Q F G) (r : Q ⟶ P) :
    C(C(P, F.surface.X), C(Q, G.surface.X)) :=
  ContinuousMap.curry ⟨_, b.base_ct.comp
    (continuous_snd.prodMk (continuous_fst.eval ((prism_ct r).comp continuous_snd)))⟩

def groupoidMap (b : EmbeddingFamily Q F G) (r : Q ⟶ P) :
    SurfacePathGroupoid P F ⥤ SurfacePathGroupoid Q G :=
  FundamentalGroupoid.map (b.parameterMap r)

lemma thread_id : (refl P F).groupoidMap (𝟙 P) = 𝟭 _ := FundamentalGroupoid.map_id

lemma thread_comp (b : EmbeddingFamily Q F G) (c : EmbeddingFamily R G H)
    (r : Q ⟶ P) (s : R ⟶ Q) :
    b.groupoidMap r ⋙ c.groupoidMap s = ((b.pull s).comp c).groupoidMap (s ≫ r) :=
  (FundamentalGroupoid.map_comp _ _).symm

end EmbeddingFamily

namespace AtlasContexts
variable {A : Atlas} {g : Bool} {x y z : AtlasContexts A g}

abbrev surfacePathGroupoid (x : AtlasContexts A g) (i : x.Pos) :=
  SurfacePathGroupoid x.prism (x.productChart i)

abbrev pushPath (f : x ⟶ y) {i j} (h : hits f i j) :
    x.surfacePathGroupoid i ⥤ y.surfacePathGroupoid j :=
  (embeddingFamily f h).groupoidMap (path f)

lemma pushPath_id (i : x.Pos) :
    pushPath (𝟙 x) (i := i) (j := i) rfl = 𝟭 _ := EmbeddingFamily.thread_id

lemma pushPath_comp {f : x ⟶ y} {k : y ⟶ z} {i j l}
    (hf : hits f i j) (hk : hits k j l) :
    pushPath f hf ⋙ pushPath k hk =
      pushPath (f ≫ k) ⟨j, hk, hf⟩ := by
  unfold pushPath
  rw [embeddingFamily_comp hf hk]
  exact EmbeddingFamily.thread_comp ..

lemma pushPath_pick {n} (r : Fin n → x.Pos) (hr : Injective r) (j : Fin n) :
    pushPath (x.restrictSlots r hr) (j := j) (i := r j) rfl = 𝟭 _ := EmbeddingFamily.thread_id

end AtlasContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

namespace HeightCuts

open OAI.CategoryTheory.DG _root_.CategoryTheory Skein.Cylinder

variable {P Q : Topology.Prism} {F G H : ProductChart}

section Lifting

open Skein.FramedFamily Skein.PhasedTangle

lemma strip_final {a b c : ℕ} {R : OpenManifold a} {U V : Manifold.Collars.OrientedManifold b}
    (j : Manifold.Collars.OrientedEmbedding U V) {W : OpenManifold c}
    {f : R.X × W.X → U.X}
    {s : Set (R.X × W.X)} {x : R.X × W.X} (mem : x ∈ s)
    (k : SmoothGermWithin (R.prod W) V.toOpenManifold (j.f ∘ f) s x) :
    SmoothGermWithin (R.prod W) U.toOpenManifold f s x := by
  have : Nonempty U.X := ⟨f x⟩
  have i := j.inj.hasLeftInverse
  obtain ⟨g, hg⟩ := i
  have h := ((place_here j (f x)).of_left (g := g) (Eventually.of_forall hg)).smoothAt
  have e : g ∘ j.f ∘ f = f := funext fun z => hg _
  rw [← e]
  exact SmoothAt.compOn (A := R.prod W) (B := V.toOpenManifold) (C := U.toOpenManifold)
    (f := j.f ∘ f) h k mem

lemma peel_pp {n : ℕ} {S T U : Manifold.Collars.OrientedManifold n}
    (j : Manifold.Collars.OrientedEmbedding T U)
    {f : P → Manifold.Collars.OrientedEmbedding S T} (k : PlacementPiecewiseSmooth
        (fun p => (f p).comp j)) :
    PlacementPiecewiseSmooth f := by
  refine k.mono fun q h x hx => strip_final j ?_ ?_
  · exact hx
  · exact h x hx

lemma peel_embeddingFamily (j : Manifold.Collars.OrientedEmbedding G.surface H.surface)
    (u : EmbeddingFamily P F H)
    (k : ∀ p y, u.base p y ∈ range j.f) :
    ∃ v : EmbeddingFamily P F G,
      v.comp (.constFamily P (.straight j)) = u := by
  choose c hc using k
  let e := FiberEmbedding.straight j
  let f := fun p (z : (total F.surface).X) =>
    (((u.embedding p).place.f z).1, c p z.2)
  have w (p) : e.place.f ∘ f p = (u.embedding p).place.f :=
    funext fun z => Prod.ext rfl ((hc ..).trans ((u.embedding p).base_eq z.1 z.2).symm)
  let l := fun p => show FiberEmbedding F.surface G.surface from
    { flip := (u.embedding p).flip
      base := c p
      place := ⟨f p, e.place.preservesOrientation.of_comp_left e.place.inj (by rw [w]; exact (u.embedding p).place.preservesOrientation),
        Injective.of_comp (f := e.place.f) (by rw [w]; exact (u.embedding p).place.inj)⟩
      base_eq := fun _ _ => rfl
      equivariant := (u.embedding p).equivariant }

  have lp : PlacementPiecewiseSmooth (fun p => (l p).place) := by
    apply peel_pp e.place
    have eq : (fun p => (l p).place.comp e.place) = (fun p => (u.embedding p).place) :=
      funext fun p => Manifold.Collars.OrientedEmbedding.ext_fun (w p)
    rw [eq]; exact u.smooth
  exact ⟨⟨l, lp, u.flip, u.bit⟩,
    EmbeddingFamily.ext (fun p => FiberEmbedding.ext (Bool.xor_false _) (w p))⟩

lemma peel_embeddingFamily_unique (j : Manifold.Collars.OrientedEmbedding G.surface H.surface)
    (v v' : EmbeddingFamily P F G)
    (k : v.comp (.constFamily P (.straight j)) = v'.comp (.constFamily P (.straight j))) :
    v = v' := by
  apply EmbeddingFamily.ext
  intro p
  have e := congrArg (fun b => b.embedding p) k
  apply FiberEmbedding.ext
  · have z := congrArg FiberEmbedding.flip e
    change ((v.embedding p).flip ^^ false) = ((v'.embedding p).flip ^^ false) at z
    simpa using z
  · exact funext fun x => (FiberEmbedding.straight j).place.inj
      (congrArg (fun r => r.place.f x) e)

end Lifting

open AtlasContexts

variable {A : Atlas}

abbrev ActiveContexts (A : Atlas) := ActiveCat (AtlasContexts A)

abbrev surfaceContext (A : Atlas) (l : A.Label) (P : Topology.Prism) : ActiveContexts A :=
  ⟨AtlasContexts.one P l⟩

variable {x y z : ActiveContexts A} {l : A.Label}

abbrev Slots (x : ActiveContexts A) := x.underlying.Pos

abbrev atlasContextsProductChart (x : ActiveContexts A) := x.underlying.productChart

lemma exists_hit (f : x ⟶ y) (i : Slots x) :
    ∃ j, hits f.underlying i j :=
  (active_iff _).mp f.active i

lemma hits_surfaceContext (f : x ⟶ surfaceContext A l P) (i : Slots x) :
    hits f.underlying i (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := exists_hit f i
  exact (show j = (0 : Fin 1) from Subsingleton.elim ..) ▸ hj

abbrev atlasContextsEmbeddingFamily (f : x ⟶ surfaceContext A l P) (i : Slots x) :
    EmbeddingFamily P (atlasContextsProductChart x i) (A.productChart l) :=
  embeddingFamily f.underlying (hits_surfaceContext f i)

lemma atlasContextsEmbeddingFamily_comp (f : x ⟶ y) (g : y ⟶ surfaceContext A l P)
    {i : Slots x} {j : Slots y} (h : hits f.underlying i j) :
    atlasContextsEmbeddingFamily (f ≫ g) i =
      ((embeddingFamily f.underlying h).pull (AtlasContexts.path g.underlying)).comp
        (atlasContextsEmbeddingFamily g j) :=
  embeddingFamily_comp h (hits_surfaceContext g j)

lemma atlasContextsEmbeddingFamily_apart (f : x ⟶ surfaceContext A l P) :
    Pairwise fun i j => (atlasContextsEmbeddingFamily f i).DisjointImages
      (atlasContextsEmbeddingFamily f j) :=
  fun _ _ ne => (disjointFamily f.underlying _).disjointImages ne _ _

lemma atlasContextsEmbeddingFamily_flip (f : x ⟶ surfaceContext A l P) (i) :
    (atlasContextsEmbeddingFamily f i).flip = false :=
  (disjointFamily f.underlying _).ok i _ rfl

lemma surfaceContext_ext {f g : x ⟶ surfaceContext A l P} (p : AtlasContexts.path f.underlying =
      AtlasContexts.path g.underlying)
    (h : ∀ i, atlasContextsEmbeddingFamily f i = atlasContextsEmbeddingFamily g i) :
    f = g := by
  refine ActiveCat.Hom.ext (AtlasContexts.ext p fun j => ?_)
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim ..
  exact DisjointFamily.ext (fun i => iff_of_true (hits_surfaceContext ..) (hits_surfaceContext ..))
    (fun i _ _ => h i)

def surfaceMorphism (p : P ⟶ x.underlying.prism)
    (b : ∀ i, EmbeddingFamily P (atlasContextsProductChart x i) (A.productChart l))
    (d : Pairwise fun i j => (b i).DisjointImages (b j))
    (h : ∀ i, (b i).flip = false) :
    x ⟶ surfaceContext A l P where
  underlying := AtlasContexts.morphism p (fun _ => DisjointFamily.full b d (fun i _ => h i))
    (fun _ _ _ _ _ => Subsingleton.elim ..)
  active := (active_iff _).mpr (fun _ => ⟨(0 : Fin 1), trivial⟩)

structure PatchFamily (A : Atlas) (l : A.Label) where
  n : ℕ
  label : Fin n → A.Label
  place (i : Fin n) : Manifold.Collars.OrientedEmbedding (A.productChart (label i)).surface (A.productChart l).surface
  disjoint : Pairwise fun i j => Disjoint (range (place i).f) (range (place j).f)

namespace PatchFamily

variable (g : PatchFamily A l)

abbrev patchContexts (P : Topology.Prism) : ActiveContexts A :=
  ⟨AtlasContexts.list P g.label⟩

abbrev inclusion (P : Topology.Prism) : g.patchContexts P ⟶ surfaceContext A l P :=
  surfaceMorphism (𝟙 _) (fun i => .constFamily _ (.straight (g.place i)))
    (fun _ _ ne _ => g.disjoint ne) (fun _ => rfl)

lemma inclusion_comp (f : x ⟶ g.patchContexts P)
    {i : Slots x} {j : Fin g.n} (h : hits f.underlying i j) :
    atlasContextsEmbeddingFamily (f ≫ g.inclusion P) i =
      (embeddingFamily f.underlying h).comp (.constFamily _ (.straight (g.place j))) :=
  atlasContextsEmbeddingFamily_comp _ _ h

def region : Set (A.productChart l).surface.X := ⋃ i, range (g.place i).f

lemma open_region : IsOpen g.region :=
  isOpen_iUnion fun i => (g.place i).embedding.isOpen_range

lemma hit_place (f : x ⟶ g.patchContexts P)
    {i : Slots x} {j : Fin g.n} (h : hits f.underlying i j) (p : P) (z) :
    (atlasContextsEmbeddingFamily (f ≫ g.inclusion P) i).base p z ∈ range (g.place j).f := by
  rw [inclusion_comp _ _ h]
  exact ⟨_, rfl⟩

lemma in_region (f : x ⟶ g.patchContexts P) (i : Slots x) (p : P) (z) :
    (atlasContextsEmbeddingFamily (f ≫ g.inclusion P) i).base p z ∈ g.region := by
  obtain ⟨j, k⟩ := exists_hit f i
  exact mem_iUnion.mpr ⟨j, g.hit_place f k _ _⟩

lemma inclusion_mono (hx : ∀ i, Nonempty (atlasContextsProductChart x i).surface.X)
    {a b : x ⟶ g.patchContexts P} (e : a ≫ g.inclusion P = b ≫ g.inclusion P) :
    a = b := by
  refine ActiveCat.Hom.ext (AtlasContexts.ext ?_ (fun j => DisjointFamily.ext (fun i => ?_)
        (fun i u v => ?_)))
  · have k := congrArg (fun f => AtlasContexts.path f.underlying) e
    change 𝟙 _ ≫ AtlasContexts.path a.underlying = 𝟙 _ ≫ AtlasContexts.path b.underlying at k
    rwa [Category.id_comp, Category.id_comp] at k
  · obtain ⟨j', w⟩ := exists_hit a i
    obtain ⟨j'', h⟩ := exists_hit b i
    obtain ⟨z⟩ := hx i
    obtain rfl : j' = j'' := by
      by_contra ne
      exact disjoint_left.mp (g.disjoint ne) (g.hit_place a w P.point z)
        (e.symm ▸ g.hit_place b h P.point z)
    exact ⟨fun u => (AtlasContexts.clear_of_atlasMap a.underlying w u) ▸ h,
      fun u => (AtlasContexts.clear_of_atlasMap b.underlying h u) ▸ w⟩
  · apply peel_embeddingFamily_unique (g.place j)
    rw [← inclusion_comp, ← inclusion_comp, e]

lemma exists_common_chart {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    {f : S → (A.productChart l).surface.X} (hf : Continuous f) (h : ∀ z, f z ∈ g.region) :
    ∃ j, ∀ z, f z ∈ range (g.place j).f := by
  obtain ⟨z⟩ := ‹ConnectedSpace S›.toNonempty
  obtain ⟨j, u⟩ := mem_iUnion.mp (h z)
  let V := ⋃ k, ⋃ (_ : j ≠ k), range (g.place k).f
  refine ⟨j, fun w =>
    (isPreconnected_range hf).subset_left_of_subset_union (v := V)
      (g.place j).embedding.isOpen_range
      (isOpen_iUnion fun k => isOpen_iUnion fun _ => (g.place k).embedding.isOpen_range)
      ?_ ?_ ?_ (mem_range_self w)⟩
  · exact disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun ne => g.disjoint ne
  · rintro _ ⟨w', rfl⟩
    obtain ⟨k, a⟩ := mem_iUnion.mp (h w')
    by_cases e : j = k
    · exact .inl (e.symm ▸ a)
    · exact .inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨e, a⟩⟩)
  · exact ⟨_, mem_range_self z, u⟩

lemma inclusion_wireTransport (hx : ∀ i, ConnectedSpace (atlasContextsProductChart x i).surface.X)
    (f : x ⟶ surfaceContext A l P)
    (h : ∀ i p z, (atlasContextsEmbeddingFamily f i).base p z ∈ g.region) :
    ∃ k : x ⟶ g.patchContexts P, k ≫ g.inclusion P = f := by
  let : ConnectedSpace P := {
    toNonempty := ⟨P.point⟩
    toPreconnectedSpace := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  }
  choose j hj using fun i =>
    g.exists_common_chart (atlasContextsEmbeddingFamily f i).base_ct (fun z => h i z.1 z.2)
  choose v hv using fun i =>
    peel_embeddingFamily (G := atlasContextsProductChart (g.patchContexts P) (j i))
      (g.place (j i)) (atlasContextsEmbeddingFamily f i) (fun p z => hj i (p, z))
  have hc (i) (k : Fin g.n) (e : j i = k) :
      EmbeddingFamily.comp (e ▸ v i : EmbeddingFamily P _ (atlasContextsProductChart (g.patchContexts P) k))
        (.constFamily _ (.straight (g.place k))) = atlasContextsEmbeddingFamily f i := by
    cases e; exact hv i
  let s : PlacementMorphism x.underlying (g.patchContexts P).underlying := {
    path := AtlasContexts.path (y := (surfaceContext A l P).underlying) f.underlying
    send := j
    embeddingFamily := v
    disjointImages := by
      intro i i' k ne e e' p
      have d := atlasContextsEmbeddingFamily_apart f ne
      dsimp only at d
      rw [← hc i _ e, ← hc i' _ e'] at d
      rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, eq⟩
      exact disjoint_left.mp (d p) (mem_range_self z)
        ⟨w, congrArg (g.place k).f eq⟩
    ok := by
      intro i _
      have e := (congrArg EmbeddingFamily.flip (hv i)).trans (atlasContextsEmbeddingFamily_flip f i)
      change ((v i).flip ^^ false) = false at e
      rwa [Bool.xor_false] at e
  }
  refine ⟨⟨s.move, s.active⟩, surfaceContext_ext (Category.id_comp _) (fun i => ?_)⟩
  have e : hits s.move i (j i) := rfl
  rw [inclusion_comp g _ e]
  exact hv i

def Connected : Prop := ∀ i, ConnectedSpace (A.productChart (g.label i)).surface.X

variable {g} {d e : PatchFamily A l}

lemma cancel (hx : g.Connected) {f f' : g.patchContexts P ⟶ d.patchContexts P}
    (w : f ≫ d.inclusion P = f' ≫ d.inclusion P) : f = f' :=
  d.inclusion_mono (fun i => (hx i).toNonempty) w

lemma exists_factor (P : Topology.Prism) (c : g.Connected) (h : g.region ⊆ d.region) :
    ∃ k : g.patchContexts P ⟶ d.patchContexts P, k ≫ d.inclusion P = g.inclusion P :=
  d.inclusion_wireTransport (x := g.patchContexts P) c (g.inclusion P)
    (fun i _ z => h (mem_iUnion.mpr ⟨i, z, rfl⟩))

def factor (P : Topology.Prism) (c : g.Connected) (h : g.region ⊆ d.region) :
    g.patchContexts P ⟶ d.patchContexts P :=
  (exists_factor P c h).choose

theorem factor_inclusion (P : Topology.Prism) (c : g.Connected) (h : g.region ⊆ d.region) :
    factor P c h ≫ d.inclusion P = g.inclusion P :=
  (exists_factor P c h).choose_spec

def full (A : Atlas) (l : A.Label) : PatchFamily A l where
  n := 1
  label _ := l
  place _ := .refl _
  disjoint := fun _ _ ne => (ne (Subsingleton.elim ..)).elim

lemma full_region : (full A l).region = univ := by
  ext x
  exact iff_of_true (mem_iUnion.mpr ⟨(0 : Fin 1), x, rfl⟩) trivial

lemma full_inclusion : (full A l).inclusion P = 𝟙 (surfaceContext A l P) := by
  refine surfaceContext_ext rfl (fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact EmbeddingFamily.ext fun _ => FiberEmbedding.ext rfl rfl

end PatchFamily
end HeightCuts
end Holonomy

end

end OAI.Geometry.ExoticSphere

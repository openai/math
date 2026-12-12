import OAI.Geometry.Manifold.Collars.DisjointUnions
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Covering placements identify tangle components and allow compatible decorations to be glued.
-/

/-! Lifting through placements. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}
variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {P : OpenManifold k} {s : Set P.X}
section
variable {b : ∀ i, Background h (M i)} {c : Background h N}
namespace Insertion

theorem decoratedTangle_injective (F : Insertion b c) : Injective F.insert :=
  fun a a' h => funext fun i => DecoratedTangle.ext (by rw [← F.pull_insert, ← F.pull_insert a', h])

/-- Lift condition relative to a sample. -/
structure Admits (F : Insertion b c) (a : ∀ i, DecoratedTangle (b i)) (y : DecoratedTangle c) :
    Prop where
  off : EqOn y.field (F.insert a).field F.interiorPlacements.imageᶜ
  tail (i : ι) : ∀ᶠ x in cocompact (M i).inside.X,
    y.field ((F.placements i).f x) = (F.insert a).field ((F.placements i).f x)

theorem Admits.lift {F : Insertion b c} {a : ∀ i, DecoratedTangle (b i)} {y : DecoratedTangle c}
    (hy : F.Admits a y) :
    y ∈ range F.insert := by
  let l i := gaugePull (Inner (M i)) (F.placements i).f (F.gauges i) y.field
  have hg i : CompatibleField h (Inner (M i)) (b i).phases (l i) := fun x =>
    let hp := place_here (F.placements i) x
    (y.compatible _).pull hp.smoothAt (.of_forall fun _ => trivial) ((F.gaugeOn i).loc trivial)
      (fun h => ((y.compatible _).regularFrame.surjective h).comp hp.bij.2)
  have ht i : l i =ᶠ[cocompact (M i).inside.X] (a i).field := by
    rw [← F.pull_insert]
    exact (hy.tail i).mono fun _ hx => gaugePull_mono hx
  let z i := realizeNear (hg i) (a i) (ht i)
  exact ⟨z, DecoratedTangle.ext (GaugedPlacements.PullsBack.unique (A := F.interiorPlacements)
    (F.pull_insert z) (fun i => rfl) ((F.insert_eq_off z a).trans hy.off.symm))⟩

/-- Exhaustive slots. -/
def CoversTarget (F : Insertion b c) : Prop := ∀ x, x ∈ F.interiorPlacements.image

variable {F : Insertion b c}

theorem CoversTarget.slot (hF : F.CoversTarget) (y : N.inside.X) :
    ∃ i x, (F.placements i).f x = y :=
  mem_iUnion.mp (hF y)

theorem CoversTarget.closed (hF : F.CoversTarget) (i : ι) :
    IsClosedEmbedding (F.placements i).f := by
  refine ⟨(F.placements i).embedding.isEmbedding, isOpen_compl_iff.mp (?_)⟩
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨j, x, rfl⟩ := hF.slot y
  have hij : i ≠ j := by rintro rfl; exact hy ⟨x,rfl⟩
  exact ⟨_, disjoint_right.mp (F.disjoint_ranges hij), (F.placements j).embedding.isOpen_range,
      ⟨x, rfl⟩⟩

theorem CoversTarget.surjective (hF : F.CoversTarget) (a : ∀ i, DecoratedTangle (b i)) :
    Surjective F.insert :=
  fun y => Admits.lift (a := a) ⟨fun x hx => (hx (hF x)).elim,
    fun i => (hF.closed i).tendsto_cocompact.eventually (y.agree (F.insert a))⟩

end Insertion
end

theorem InsertionFamilyOn.pull
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hF : InsertionFamilyOn P s F) {x : ∀ p i, DecoratedTangle (b p i)}
    (hy : DecoratedTangleFamilyOn P s (fun p => (F p).insert (x p)))
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (ht : ∀ i, ∀ᶠ z in cocompact (M i).inside.X, ∀ p ∈ s,
      ((F p).insert (x p)).field (((F p).placements i).f z) =
        ((F p).insert (a p)).field (((F p).placements i).f z))
    (i : ι) : DecoratedTangleFamilyOn P s (fun p => x p i) := by
  let f (z : P.X × (M i).inside.X) := ((F z.1).placements i).f z.2
  let g (z : P.X × (M i).inside.X) := (F z.1).gauges i z.2
  apply (ha i).of_near
  · filter_upwards [ht i] with z hz p hp
    rw [← (F p).pull_insert, ← (F p).pull_insert (a p)]
    exact gaugePull_mono (hz p hp)
  · intro z hz
    have E :
        (fun p => (x p i).field) = familyGaugePull _ f g (fun p => ((F p).insert (x p)).field) :=
      funext fun p => ((F p).pull_insert _ i).symm
    have G := hy.compatible («over» f z) hz
    rw [E]
    exact G.pull (area hz) (hF.smooth i z hz) self_mem_nhdsWithin
      ((hF.gauge i).loc hz) (fun h => (G.regularFrame.surjective hz h).comp (place_here ((F z.1).placements i) z.2).bij.2)

theorem Insertion.CoversTarget.pull [Finite ι]
    {b : ∀ i, Background h (M i)} {c : Background h N} {F : Insertion b c}
    (hF : F.CoversTarget) {x : P.X → ∀ i, DecoratedTangle (b i)}
    (hy : DecoratedTangleFamilyOn P s (fun p => F.insert (x p)))
    (i : ι) : DecoratedTangleFamilyOn P s (fun p => x p i) := by
  by_cases he : s.Nonempty
  · let a := x he.some
    exact (InsertionFamilyOn.const F).pull hy (fun _ => a) (fun _ => .const _)
      (fun j => (hF.closed j).tendsto_cocompact.eventually
        (hy.agree (.const (F.insert a)))) i
  · exact .empty he

theorem boundary_field {A : OpenManifold 2} {L : A.X → LocalPhases} {a : Field A}
    (hb : RegularBackground h L univ) (hg : CompatibleField h A L a)
    (hs : ∀ᶠ x in cocompact A.X, L x = 1 ∧ a x = 0) :
    ∃ d : Boundary h A, d.phases = L ∧ d.field = a := by
  obtain ⟨K, hK, h⟩ := mem_cocompact.mp hs
  have hi : TangleCategory.support a.frame ⊆ K :=
    fun _ hx => by_contradiction (fun he => hx (congrArg Fiber.frame (h he).2))
  have hn := fun x => (hg x).regularFrame
  obtain ⟨p, e⟩ := mk_spot hn (hK.of_isClosed_subset (closed_of_regularFrameAt hn) hi)
  have e : makeField p.w a.phase = a := Field.ext e rfl
  exact ⟨⟨p, a.phase, L, hb, by rw [e]; exact hg, by rw [e]; exact hs⟩, rfl, e⟩

/-! Finite coproduct assembly. -/
section
variable {D : ι → Manifold.Collars.OrientedManifold n} {A : Manifold.Collars.OrientedManifold n}

private theorem glue_field (s : Manifold.Collars.Decomposition (fun i => (D i).X) A.X)
    (hp : ∀ i, Manifold.Orientation.PreservesOrientation (D i).orientation A.orientation
        (s.inclusion i))
    {L : ∀ i, (D i).X → LocalPhases} (hb : ∀ i, RegularBackground h (L i) univ)
    {a : ∀ i, Field (D i).toOpenManifold}
    (ha : ∀ i, CompatibleField h (D i).toOpenManifold (L i) (a i)) :
    RegularBackground h (s.glue L) univ ∧
    ∃ y, CompatibleField h A.toOpenManifold (s.glue L) y ∧
      ∀ i, gaugePull (D i).toOpenManifold (s.inclusion i) 1 y = a i := by

  let p : GaugedPlacements D A := ⟨fun i => ⟨_, hp i, s.inj i⟩, by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact hij (s.tag h).symm, 1⟩
  have he i : s.glue L ∘ s.inclusion i = L i := funext (s.desc_put L i)
  have hf i x : LocalDiffeoAt (D i).toOpenManifold A.toOpenManifold (s.inclusion i) x :=
    place_here (p.placements i) x
  refine ⟨⟨?_, ?_⟩, p.glueFields a 0, ?_, (p.extendsFields a 0).read⟩
  · intro z _
    obtain ⟨i, x, rfl⟩ := s.cover z
    let h := hf i x
    apply (((hb i).reg (h.inv (s.inclusion i x)) trivial).comp
      (v := univ) (f := h.inv) (by rw [nhdsWithin_univ,nhdsWithin_univ]; exact h.localDiffeoAt_inv.continuous)).congr trivial
    rw [nhdsWithin_univ, ← he i]
    exact h.right.mono fun _ hx => congrArg (s.glue L) hx
  · intro hb' z _
    obtain ⟨i, x, rfl⟩ := s.cover z
    rw [s.desc_put]
    exact (hb i).unphased hb' trivial
  · intro z
    obtain ⟨i, x, rfl⟩ := s.cover z
    have ee : gaugePull (D i).toOpenManifold (s.inclusion i) 1 (p.glueFields a 0) = a i :=
      (p.extendsFields a 0).read i
    exact compatible_rise (hf i x) (U := univ)
      (by rw [nhdsWithin_univ, nhdsWithin_univ, (hf _ _).map]) .refl
      (by rw [he, ee]; exact ha i x)

end

theorem vanishes {A : OpenManifold k} {B : OpenManifold n} {f : A.X → B.X}
    {b : Field B} {x : A.X} (hf : LocalDiffeoAt A B f x) (h : gaugePull A f 1 b x = 0) :
    b (f x) = 0 :=
  (gaugePull_cancel hf.bij.2).mp (h.trans (congrFun (gaugePull_zero f) x).symm)

theorem gaugePull_comp_one {A : OpenManifold m} {B : OpenManifold n} {x : A.X} {f : A.X → B.X}
    {C : OpenManifold k} {i : B.X → C.X}
    (hf : SmoothAt A B f x) (hi : SmoothAt B C i (f x)) (c : Field C) :
    gaugePull A f 1 (gaugePull B i 1 c) x = gaugePull A (i ∘ f) 1 c x := by
  rw [gaugePull_comp hf hi c, mul_one]; rfl

section
variable [Finite ι] (g : Manifold.Collars.CollaredDecomposition M N)

theorem glue_atInfinity {p : N.inside.X → Prop}
    (h : ∀ i, ∀ᶠ x in atInfinity (M i), p (g.componentInteriorMap i x)) : ∀ᶠ x in atInfinity N, p x := by
  choose K hc hk using fun i => (eventually_atInfinity _ _).mp (h i)
  refine (eventually_atInfinity _ _).mpr
    ⟨_, isCompact_iUnion fun i => (hc i).image (g.point_embedding i).continuous, ?_⟩
  intro y
  obtain ⟨i, x, rfl⟩ := g.core.cover y
  intro hy
  exact hk i x (fun he => hy (mem_iUnion.mpr ⟨i, _, he, g.interior_eq i x⟩))

abbrev collarMaps (g : Manifold.Collars.CollaredDecomposition M N) (i) :=
  Prod.map (g.boundaryMap i) (id : OpenUnit → OpenUnit)

theorem glue_near_boundary {p : N.bd.X × OpenUnit → Prop}
    (h : ∀ i, ∀ᶠ x in nearBoundary (M i), p (collarMaps g i x)) : ∀ᶠ x in nearBoundary N, p x := by
  choose d hd using (show ∀ i, ∃ d : OpenUnit, ∀ x, x.2 < d → p (collarMaps g i x) from h)
  let : Nonempty (OpenUnit) := ⟨⟨1/2, by norm_num⟩⟩
  obtain ⟨D, hD⟩ := Finite.exists_ge d
  refine ⟨D, ?_⟩
  rintro ⟨y, t⟩
  obtain ⟨i, x, rfl⟩ := g.edge.cover y
  intro ht
  exact hd i (x, t) (ht.trans_le (hD i))

structure ComponentIdentification {b : ∀ i, Background h (M i)} {c : Background h N}
    (F : Insertion b c) :
    Prop where
  bordL (i : ι) : c.boundary.phases ∘ g.boundaryMap i = (b i).boundary.phases
  matchesBoundary (i : ι) : gaugePull (M i).bd (g.boundaryMap i) 1 c.boundary.field = (b i).boundary.field
  bulkL (i : ι) : c.phases ∘ g.componentInteriorMap i = (b i).phases
  bulk (i : ι) : (F.placements i).f = g.componentInteriorMap i
  gauge (i : ι) : F.gauges i = 1

omit [Finite ι] in
theorem ComponentIdentification.joint {b : ∀ i, Background h (M i)} {c : Background h N}
    {F : Insertion b c}
    (h : ComponentIdentification g F) : F.CoversTarget := by
  intro y
  obtain ⟨i, x, rfl⟩ := g.core.cover y
  exact mem_iUnion.mpr ⟨i, x, congrFun (h.bulk i) x⟩

theorem componentIdentification {b : ∀ i, Background h (M i)} (a : ∀ i, DecoratedTangle (b i)) :
    ∃ c, ∃ F : Insertion b c, ComponentIdentification g F := by
  have hre i x : LocalDiffeoAt (M i).bd N.bd (g.boundaryMap i) x := g.localDiffeo i x
  have hco i x : LocalDiffeoAt (Inner (M i)) (Inner N) (g.componentInteriorMap i) x :=
    place_here (g.level i).inside x
  have hw i z : LocalDiffeoAt (CollarDomain (M i)) (CollarDomain N) (collarMaps g i) z :=
    (hre i z.1).prod localDiffeoAt_id

  obtain ⟨hb, y, hy, he⟩ :=
    glue_field (D := fun i => (M i).orientedBoundary) (A := N.orientedBoundary)
    g.edge g.boundaryMap_positive (fun i => (b i).boundary.regularBackground) (fun i => (b i).boundary.compatible)
  obtain ⟨d, hL, hd⟩ := boundary_field hb hy (by
    choose K hc hk using fun i => mem_cocompact.mp (b i).boundary.trivialAtInfinity
    filter_upwards [(isCompact_iUnion fun i =>
      (hc i).image (g.edge_open i).continuous).compl_mem_cocompact] with z hz
    obtain ⟨i, x, rfl⟩ := g.edge.cover z
    have h := hk i (show x ∈ (K i)ᶜ from fun hx => hz (mem_iUnion.mpr ⟨i, x, hx, rfl⟩))
    exact ⟨(g.edge.desc_put _ _ _).trans h.1,
      vanishes (hre i x) ((congrFun (he i) x).trans h.2)⟩)
  subst y
  have hbL i : d.phases ∘ g.boundaryMap i = (b i).boundary.phases := by
    rw [hL]
    exact funext (g.edge.desc_put _ i)

  let L := g.core.glue (fun i => (b i).phases)
  have hcL i x : L (g.componentInteriorMap i x) = (b i).phases x := g.core.desc_put _ _ _

  obtain ⟨hbase, p, hp, hread⟩ := glue_field (D := fun i => (M i).inside) (A := N.inside)
    g.core g.pos (fun i => (b i).regularBackground) (fun i => (a i).compatible)
  have hr i : N.body.innerCollar ∘ collarMaps g i = g.componentInteriorMap i ∘ (M i).body.innerCollar :=
    funext fun z => (g.map_innerCollar i z.1 z.2).symm
  let c : Background h N := ⟨d, L, hbase,
    glue_atInfinity g (fun i => (b i).trivialAtInfinity.mono (fun x hx => (hcL i x).trans hx)),
    glue_near_boundary g (fun i => (b i).collar.mono (fun z hz =>
      (congrArg L (congrFun (hr i) z)).trans ((hcL i _).trans
        (hz.trans (congrFun (hbL i) z.1).symm))))⟩
  have hor : ∀ᶠ z in nearBoundary N, MatchesBoundary N d.field p z := glue_near_boundary g (by
    intro i
    filter_upwards [(a i).collar] with z hz
    unfold MatchesBoundary
    rw [mem_ofPred_eq, ← gaugePull_cancel (g := 1) (hw i z).bij.2,
      gaugePull_comp_one (hw _ _).smoothAt (strip_here N _).smoothAt,
      gaugePull_comp_one (hw _ _).smoothAt smoothAt_fst,
      hr, ← gaugePull_comp_one (strip_here _ _).smoothAt (hco _ _).smoothAt,
      show Prod.fst ∘ collarMaps g i = g.boundaryMap i ∘ Prod.fst from rfl,
      ← gaugePull_comp_one smoothAt_fst (hre _ _).smoothAt,
      show g.componentInteriorMap i = g.core.inclusion i from rfl, show g.boundaryMap i =
        g.edge.inclusion i from rfl,
      hread, he]
    exact hz)

  let y : DecoratedTangle c :=
    realize hp (glue_atInfinity g (fun i => (a i).trivialAtInfinity.mono (fun x hx =>
    vanishes (hco i x) ((congrFun (hread i) x).trans hx)))) hor
  let S : InsertionSample b c := ⟨fun i => (g.level i).inside, by
    intro i j hij; apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨z, h⟩; exact hij (g.core.tag h).symm,
    a, y, fun i => congrArg Field.frame (hread i)⟩
  refine ⟨c, S.insertion, hbL, he, (fun i => funext (hcL i)), (fun _ => rfl), ?_⟩
  intro i
  funext x
  change p.phase (g.componentInteriorMap i x) / (a i).phase x = 1
  have h : p.phase (g.componentInteriorMap i x) / 1 = (a i).phase x :=
    congrArg Fiber.phase (congrFun (hread i) x)
  rw [← h, div_one, div_self']

end

theorem exists_covering_insertion [Finite ι] {b : ∀ i, Background h (M i)}
    (a : ∀ i, DecoratedTangle (b i)) :
    ∃ N, ∃ c : Background h N, ∃ F : Insertion b c, F.CoversTarget :=
  let ⟨_, _, h⟩ :=
    componentIdentification (Manifold.Collars.DisjointUnion.collaredDecomposition M) a
  ⟨_, _, _, h.joint _⟩

section
variable {κ : Type} {J : κ → Type} {r : ∀ j, J j → ι} {L : κ → Manifold.Collars.CollaredPiece 2}

section
variable {b : ∀ i, Background h (M i)} {c : ∀ j, Background h (L j)} {d : Background h N}

private theorem factor_place {A B C : Manifold.Collars.OrientedManifold n}
    (F : Manifold.Collars.OrientedEmbedding B C) (G : Manifold.Collars.OrientedEmbedding A C)
    (h : range G.f ⊆ range F.f) :
    ∃ e : Manifold.Collars.OrientedEmbedding A B, F.f ∘ e.f = G.f := by
  choose f hf using fun x => h (mem_range_self x)
  have e : F.f ∘ f = G.f := funext hf
  exact ⟨⟨f, F.preservesOrientation.of_comp_left F.inj (by rw [e]; exact G.preservesOrientation),
    Injective.of_comp (e.symm ▸ G.inj : Injective (F.f ∘ f))⟩, e⟩

theorem Insertion.back_decoratedTangle (G : Insertion b d) (a : ∀ i, DecoratedTangle (b i)) (i) :
    pullFrame (Inner (M i)) (G.placements i).f (G.insert a).tangle.w = (a i).tangle.w :=
  congrArg Field.frame (G.pull_insert a i)

theorem Insertion.factor [∀ j, Finite (J j)] (F : Insertion c d) (G : Insertion b d)
    (hr : InputPartition r)
    (a : ∀ i, DecoratedTangle (b i)) (ha : G.insert a ∈ range F.insert)
    (hg : ∀ j i, range (G.placements (r j i)).f ⊆ range (F.placements j).f) :
    G ∈ range (F.subst b hr) := by
  obtain ⟨y, hy⟩ := ha
  choose e he using fun j i => factor_place (F.placements j) (G.placements (r j i)) (hg j i)
  have h j : ∃ H : Insertion (fun i => b (r j i)) (c j),
      H.placements = e j ∧ H.insert (fun i => a (r j i)) = y j := by
    refine (insertionSample_insertion _ ?_ _ _ ?_).exists
    · intro i i' hii
      apply disjoint_left.mpr
      rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
      have ne : r j i ≠ r j i' := fun h => hii (sigma_mk_injective (hr.1 h))
      apply disjoint_left.mp (G.disjoint_ranges ne) ⟨x, rfl⟩
      exact ⟨z, by rw [← he, ← he, comp_apply, hz]; rfl⟩
    · intro i
      rw [← F.back_decoratedTangle, ← G.back_decoratedTangle a]
      funext x
      rw [(place_here (e j i) x).smoothAt.pullFrame_comp (place_here (F.placements j) _).smoothAt,
          he, hy]

  choose H hH hy' using h
  refine ⟨H, Insertion.insertionSample_ext (funext ?_) a
      ((congrArg F.insert (funext hy')).trans hy)⟩
  intro i
  obtain ⟨j, i, rfl⟩ := hr.cover i
  rw [Insertion.placements_subst, hH]
  exact Manifold.Collars.OrientedEmbedding.ext_fun (he j i)

end

theorem InsertionFamilyOn.factor
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → ∀ j, Background h (L j)}
    {d : P.X → Background h N} {F : ∀ p, Insertion (c p) (d p)}
    (hF : InsertionFamilyOn P s F) (hr : InputPartition r)
    (H : ∀ p j, Insertion (fun i => b p (r j i)) (c p j))
    (hG : InsertionFamilyOn P s (fun p => (F p).subst (b p) hr (H p)))
    (j) [Finite (J j)] (a : ∀ p i, DecoratedTangle (b p (r j i)))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hy : DecoratedTangleFamilyOn P s (fun p => (H p j).insert (a p))) :
    InsertionFamilyOn P s (fun p => H p j) := by
  refine InsertionSmooth.familyOn ?_ a ha hy
  intro i z hz
  let f (y : P.X × (L j).inside.X) := ((F y.1).placements j).f y.2
  let g (y : P.X × (M (r j i)).inside.X) := ((H y.1 j).placements i).f y.2
  have hf : FiberwiseDiffeoAt P (Inner (L j)) (Inner N) f s («over» g z) :=
    ⟨hz, hF.smooth j _ hz, place_here ((F z.1).placements j) _⟩
  have hg : FiberwiseDiffeoAt P (Inner (M (r j i))) (Inner N) (f ∘ «over» g) s z := by
    have h := hG.smooth (r j i) z hz
    simp only [Insertion.placements_subst] at h
    exact ⟨hz, h, place_here (((H z.1 j).placements i).comp ((F z.1).placements j)) _⟩

  obtain ⟨k, hk, _, h⟩ := hf.inverse
  exact (hg.comp hk).smoothGermWithin.congr ((hg.tendsto_fiberNhds.eventually h).mono
    (fun y hy => ((F y.1).placements j).inj (congrArg Prod.snd hy)))

end

variable {T : Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)} {c : Background h N}
  {d : Background h T}

theorem InputPartition.all_one : InputPartition (fun (_ : Unit) (i : ι) => i) :=
  ⟨by rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ e; exact congrArg (Sigma.mk ()) e,
    fun i => ⟨⟨(), i⟩, rfl⟩⟩

def Insertion.bind (F : Insertion (fun _ : Unit => c) d) (G : Insertion b c) : Insertion b d :=
  F.subst b .all_one (fun _ => G)

theorem Insertion.placements_bind (F : Insertion (fun _ : Unit => c) d) (G : Insertion b c) (i) :
    (F.bind G).placements i = (G.placements i).comp (F.placements ()) :=
  F.placements_subst b .all_one (fun _ => G) () i

theorem Insertion.bind_factor [Finite ι] (F : Insertion (fun _ : Unit => c) d)
    (G : Insertion b d) (a : ∀ i, DecoratedTangle (b i))
    (ha : G.insert a ∈ range F.insert)
    (hg : ∀ i, range (G.placements i).f ⊆ range (F.placements ()).f) :
    G ∈ range F.bind :=
  let ⟨H, hH⟩ := F.factor G .all_one a ha (fun _ => hg)
  ⟨H (), hH⟩

theorem InsertionFamilyOn.bind_factor [Finite ι]
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    {d : P.X → Background h T} {F : ∀ p, Insertion (fun _ : Unit => c p) (d p)}
    (hF : InsertionFamilyOn P s F) {G : ∀ p, Insertion (b p) (c p)}
    (hG : InsertionFamilyOn P s (fun p => (F p).bind (G p)))
    (a : ∀ p i, DecoratedTangle (b p i)) (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hy : DecoratedTangleFamilyOn P s (fun p => (G p).insert (a p))) :
    InsertionFamilyOn P s G :=
  hF.factor .all_one (fun p _ => G p) hG () a ha hy

namespace Insertion.CoversTarget
variable {J : Insertion b c}

def slices (h : J.CoversTarget) :
    Manifold.Collars.Decomposition (fun i => (M i).inside.X) N.inside.X where
  inclusion i := (J.placements i).f
  union := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have hij : i = j :=
      by_contradiction fun ne => disjoint_left.mp (J.disjoint_ranges ne) ⟨x, e⟩ ⟨y, rfl⟩
    subst j; exact congrArg (Sigma.mk i) ((J.placements i).inj e),
    fun z => let ⟨i, x, e⟩ := h.slot z; ⟨⟨i, x⟩, e⟩⟩

theorem gathers (h : J.CoversTarget) (a : ∀ i, DecoratedTangle (b i)) (G : Insertion b d) :
    ∃ F : Insertion (fun _ : Unit => c) d, F.bind J = G := by
  let f := h.slices.glue (fun i => (G.placements i).f)
  have he i : f ∘ (J.placements i).f = (G.placements i).f :=
    funext (h.slices.desc_put (fun i => (G.placements i).f) i)
  have hf : Injective f := by
    intro x y
    obtain ⟨i, x, rfl⟩ := h.slot x
    obtain ⟨j, y, rfl⟩ := h.slot y
    rw [← comp_apply (f := f), ← comp_apply (f := f) (g := (J.placements j).f), he, he]
    intro e
    have hij : i = j :=
      by_contradiction fun ne => disjoint_left.mp (G.disjoint_ranges ne) ⟨x, e⟩ ⟨y, rfl⟩
    subst j
    rw [(G.placements i).inj e]

  let e : Manifold.Collars.OrientedEmbedding N.inside T.inside :=
    ⟨f, Manifold.Orientation.positive_of (by
    intro y
    obtain ⟨i, x, rfl⟩ := h.slot y
    exact ((J.placements i).preservesOrientation.pointwise x).of_comp_right (by rw [he]; exact (G.placements i).preservesOrientation.pointwise x)),hf⟩
  have hb : pullFrame (Inner N) f (G.insert a).tangle.w = (J.insert a).tangle.w := by
    funext y
    obtain ⟨i, x, rfl⟩ := h.slot y
    have he' : e.f ∘ (J.placements i).f = (G.placements i).f := he i
    change pullFrame _ e.f _ _ = _
    rw [← (place_here (J.placements i) x).cancel,
      (place_here (J.placements i) x).smoothAt.pullFrame_comp (place_here e _).smoothAt, he',
      Insertion.back_decoratedTangle, Insertion.back_decoratedTangle]
  let S : InsertionSample (fun _ : Unit => c) d :=
    ⟨fun _ => e, fun _ _ h => (h rfl).elim, fun _ => J.insert a, G.insert a, fun _ => hb⟩
  exact ⟨S.insertion, Insertion.insertionSample_ext (funext fun i => by rw [Insertion.placements_bind]; exact Manifold.Collars.OrientedEmbedding.ext_fun (he i))
    a S.insert_inputs⟩

end Insertion.CoversTarget

end

end OAI.Geometry.Skein.PhasedTangle

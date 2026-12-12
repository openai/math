import OAI.Geometry.Skein.FramedInsertion.BoundaryCharts
import OAI.Geometry.Skein.PhasedTangle.Components
import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Disjoint insertion slots with a common target combine into one unary operation on the disjoint union
of the sources.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily PhasedTangle WeightedTangle

abbrev unary (N : Manifold.Collars.CollaredPiece 2) := fun _ : Unit => N

abbrev sole {N M : Manifold.Collars.CollaredPiece 2} (d : Embedding N M) :
    Slots (unary N) M := fun _ => d

variable {I X : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {N M : Manifold.Collars.CollaredPiece 2}

def transportPort (g : Manifold.Collars.CollaredDecomposition L N) (i : I) (a : Port (L i)) :
    Port N where
  weight := a.weight
  ne := a.ne
  out := a.out
  chart := g.boundaryMap i ∘ a.chart
  pos := by
    refine a.pos.comp ?_
    split
    · exact (g.boundaryMap_positive i).pointwise _
    · exact (g.boundaryMap_positive i).neg.pointwise _

lemma transportPort_half (g : Manifold.Collars.CollaredDecomposition L N) (i) (a : Port (L i)) (z) :
    (transportPort g i a).half z = g.componentInteriorMap i (a.half z) :=
  (g.map_innerCollar i _ _).symm

lemma localDiffeoAt_boundaryMap (g : Manifold.Collars.CollaredDecomposition L N) (i) (x) :
    LocalDiffeoAt (L i).bd N.bd (g.boundaryMap i) x := g.localDiffeo i x

lemma componentInteriorMap_localDiffeoAt (g : Manifold.Collars.CollaredDecomposition L N) (i) (x) :
    LocalDiffeoAt (Inner (L i)) (Inner N) (g.componentInteriorMap i) x := (g.pos i).regular x

/-- A bare exhaustive joint placement. -/
def AssemblesObjects (g : Manifold.Collars.CollaredDecomposition L N)
    (t : ∀ i, WeightedTangle.Boundary (L i)) (r : WeightedTangle.Boundary N) :=
  ∃ F : Insertion t r, ComponentIdentification g F

structure AssemblesPorts (g : Manifold.Collars.CollaredDecomposition L N)
    (t : ∀ i, WeightedTangle.Site (L i)) (r : WeightedTangle.Site N) :
    Prop where
  sig : AssemblesObjects g (fun i => (t i).boundary) r.boundary
  cl c : AssemblesObjects g (fun i => (t i).fiber c) (r.fiber c)
  outer (j) : ∃ i k, r.port j = transportPort g i ((t i).port k)
  inner (i k) : ∃ j, transportPort g i ((t i).port k) = r.port j

variable {g : Manifold.Collars.CollaredDecomposition L N}

namespace AssemblesObjects

variable {t : ∀ i, WeightedTangle.Boundary (L i)} {r : WeightedTangle.Boundary N}

lemma boundaryFrame (h : AssemblesObjects g t r) (i) :
    pullFrame (L i).bd (g.boundaryMap i) (BoundaryFrame r) = BoundaryFrame (t i) :=
  let ⟨_, b⟩ := h
  congrArg Field.frame (b.matchesBoundary i)

lemma sample (h : AssemblesObjects g t r) (x : ∀ i, DecoratedTangle (t i)) :
    ∃ y : DecoratedTangle r, ∀ i, pullFrame (Inner (L i)) (g.componentInteriorMap i) (frame y) = frame (x i) :=
  let ⟨F, b⟩ := h
  ⟨F.insert x, fun i => by rw [← b.bulk i]; exact congrArg Field.frame (F.pull_insert x i)⟩

lemma boundaryFrame_supp (h : AssemblesObjects g t r) (i) (x) :
    g.boundaryMap i x ∈ TangleCategory.support (BoundaryFrame r) ↔ x ∈ TangleCategory.support (BoundaryFrame (t i)) := by
  rw [← h.boundaryFrame]
  exact (localDiffeoAt_boundaryMap g i x).supp_iff.symm

lemma boundaryFrame_blank (h : AssemblesObjects g t r) (e : ∀ i, BoundaryFrame (t i) = 0) :
    BoundaryFrame r = 0 := by
  funext y
  obtain ⟨i, x, rfl⟩ := g.edge.cover y
  exact (localDiffeoAt_boundaryMap g i x).cancel.mp (congrFun ((h.boundaryFrame i).trans (e i)) x)

end AssemblesObjects

namespace AssemblesPorts

variable {t : ∀ i, WeightedTangle.Site (L i)} {r : WeightedTangle.Site N}

lemma monochrome (h : AssemblesPorts g t r) {c} (k : ∀ i, SingleWeight c (t i)) :
    SingleWeight c r :=
  fun d n => (h.cl d).boundaryFrame_blank (fun i => k i _ n)

variable {u : WeightedTangle.Boundary N} {v : ℝ → WeightedTangle.Boundary N}

private lemma comb
    (hu : AssemblesObjects g (fun i => (t i).boundary) u)
    (hv : ∀ c, AssemblesObjects g (fun i => (t i).fiber c) (v c)) :
    MergesWeights (fun c => BoundaryFrame (v c)) (BoundaryFrame u) where
  disjointWeights c d y h₁ h₂ := by
    obtain ⟨i, x, rfl⟩ := g.edge.cover y
    exact (t i).mergesWeights.disjointWeights _ _ _ (((hv c).boundaryFrame_supp i x).mp h₁)
      (((hv d).boundaryFrame_supp i x).mp h₂)
  any y c h := by
    obtain ⟨i, x, rfl⟩ := g.edge.cover y
    apply (localDiffeoAt_boundaryMap g i x).cancel.mp
    rw [hu.boundaryFrame, (hv c).boundaryFrame]
    exact (t i).mergesWeights.any _ _ (((hv c).boundaryFrame_supp i x).mp h)
  none y h := by
    obtain ⟨i, x, rfl⟩ := g.edge.cover y
    apply ((localDiffeoAt_boundaryMap g i x).cancel (b' := 0)).mp
    rw [hu.boundaryFrame, pullFrame_zero]
    exact (t i).mergesWeights.none x (fun c => by_contradiction fun m =>
      (((hv c).boundaryFrame_supp i x).mpr m) (h c))

private lemma exists_compatibleFamily [Finite I]
    (hv : ∀ c, AssemblesObjects g (fun i => (t i).fiber c) (v c)) :
    ∃ a : ∀ c, DecoratedTangle (v c), DisjointWeights (fun c => frame (a c)) ∧
      FiniteWeights (fun c => frame (a c)) := by
  choose x m k using fun i => (t i).realizable
  choose y e using fun c => (hv c).sample (fun i => x i c)
  refine ⟨y, ?_, ?_⟩
  · intro c d z h₁ h₂
    obtain ⟨i, w, rfl⟩ := g.core.cover z
    apply m i c d w
    · dsimp only; rw [← e]; exact (componentInteriorMap_localDiffeoAt g i w).supp_iff.mpr h₁
    · dsimp only; rw [← e]; exact (componentInteriorMap_localDiffeoAt g i w).supp_iff.mpr h₂
  · have s : ∀ᶠ c in cofinite, ∀ i, frame (x i c) = 0 :=
      eventually_all.mpr k
    refine s.mono ?_
    intro c hc
    funext z
    obtain ⟨i, w, rfl⟩ := g.core.cover z
    exact ((componentInteriorMap_localDiffeoAt g i w).cancel (b' := 0)).mp (congrFun ((e c i).trans (hc i)) w)

private lemma marked
    (hv : ∀ c, AssemblesObjects g (fun i => (t i).fiber c) (v c)) (i j) :
    let a := transportPort g i ((t i).port j)
    pullFrame (Manifold.Collars.euclidean 2).toOpenManifold a.chart (BoundaryFrame (v a.weight)) 0 =
      .id ℝ Plane := by
  have p :
      LocalDiffeoAt (Manifold.Collars.euclidean 2).toOpenManifold (L i).bd ((t i).port j).chart 0 :=
    ((t i).port j).pos.regular
  exact (p.smoothAt.pullFrame_comp (localDiffeoAt_boundaryMap g i _).smoothAt _).symm.trans
    (by rw [(hv _).boundaryFrame]; exact (t i).marked _)

theorem fuse [Finite I] (g : Manifold.Collars.CollaredDecomposition L N)
    (t : ∀ i, WeightedTangle.Site (L i)) :
    ∃ r, AssemblesPorts g t r := by
  obtain ⟨u, hu⟩ : ∃ u, AssemblesObjects g (fun i => (t i).boundary) u :=
    componentIdentification g (fun i => (t i).viable_sig.some)
  have step (c) : ∃ v, AssemblesObjects g (fun i => (t i).fiber c) v :=
    componentIdentification g (fun i => (t i).realizable.choose c)
  choose v hv using step
  let D := Σ i, (t i).ports
  let a (x : D) := transportPort g x.1 ((t x.1).port x.2)
  have sep : Injective (Port.center ∘ a) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    obtain rfl : i = k := g.edge.tag
      (x := ((t i).port j).center) (y := ((t k).port l).center) e
    obtain rfl : j = l := (t i).injective_center (g.edge.inj i e)
    rfl
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin D
  let r : WeightedTangle.Site N := {
    boundary := u
    fiber := v
    mergesWeights := comb hu hv
    count := n
    port := a ∘ f.symm
    injective_center := sep.comp f.symm.injective
    marked j := marked hv (f.symm j).1 (f.symm j).2
    covers c hc y hy := by
      obtain ⟨i, x, rfl⟩ := g.edge.cover y
      obtain ⟨j, w, rfl⟩ := (t i).covers c hc x (((hv c).boundaryFrame_supp i x).mp hy)
      refine ⟨f ⟨i, j⟩, ?_⟩
      rw [comp_apply, f.symm_apply_apply]
      exact ⟨w, rfl⟩
    realizable := exists_compatibleFamily hv }
  exact ⟨r, hu, hv,
    fun j => ⟨(f.symm j).1, (f.symm j).2, rfl⟩,
    fun i k => ⟨_, congrArg a (f.symm_apply_apply ⟨i, k⟩).symm⟩⟩

end AssemblesPorts

def AssemblesMaps (g : Manifold.Collars.CollaredDecomposition L N) (s : Set X) (e : X → Slots L M)
    (d : X → Embedding N M) :=
  ∀ p ∈ s, ∀ i x, (d p).f (g.componentInteriorMap i x) = (e p i).f x

namespace AssemblesMaps

private lemma atEmbedding (g : Manifold.Collars.CollaredDecomposition L N) (e : Slots L M)
    (apart : Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f))) :
    ∃ d : Embedding N M, ∀ i x, d.f (g.componentInteriorMap i x) = (e i).f x := by
  let f := g.core.glue (fun i => (e i).f)
  have m i x : f (g.componentInteriorMap i x) = (e i).f x := g.core.desc_put _ i x
  refine ⟨⟨f, ?_, ?_⟩, m⟩
  · apply Manifold.Orientation.positive_of
    intro x
    obtain ⟨i, y, rfl⟩ := g.core.cover x
    apply ((g.pos i).pointwise y).of_comp_right
    rw [show f ∘ g.componentInteriorMap i = (e i).f from funext (m i)]
    exact (e i).preservesOrientation.pointwise y
  · intro x y k
    obtain ⟨i, u, rfl⟩ := g.core.cover x
    obtain ⟨j, v, rfl⟩ := g.core.cover y
    have h := (m i u).symm.trans (k.trans (m j v))
    obtain rfl : i = j := by_contradiction fun n => disjoint_right.mp (apart n) ⟨v, rfl⟩ ⟨u, h⟩
    rw [(e i).inj h]

variable {k : ℕ} {A : OpenManifold k} {s : Set A.X} {e : A.X → Slots L M}
  {d : A.X → Embedding N M} {p : A.X}

lemma gather (g : Manifold.Collars.CollaredDecomposition L N) (h : DisjointFamily A s e)
    (ns : s.Nonempty) :
    ∃ d, AssemblesMaps g s e d := by
  choose d hd using fun p : s => atEmbedding g (e p.val) (h.disjoint _ p.prop)
  obtain ⟨ρ, r⟩ := exists_retract ns
  exact ⟨d ∘ ρ, fun p hp i x =>
    (hd (ρ p) i x).trans (congrArg (fun y => (e y i).f x) (r.fix hp))⟩

lemma exterior_eq (h : AssemblesMaps g s e d) (hp : p ∈ s) :
    Exterior (sole (d p)) = Exterior (e p) := by
  apply congrArg compl
  ext x
  rw [mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨_, y, rfl⟩
    obtain ⟨i, z, rfl⟩ := g.core.cover y
    exact ⟨i, z, (h p hp i z).symm⟩
  · rintro ⟨i, y, rfl⟩
    exact ⟨(), _, h p hp i y⟩

lemma compactlyContained (h : AssemblesMaps g s e d) {U} (k : CompactlyContained s e U) :
    CompactlyContained s (sole ∘ d) U :=
  let ⟨K, a, b, c, v⟩ := k
  ⟨K, a, b, c, fun q hq _ y => by
    obtain ⟨i, x, rfl⟩ := g.core.cover y
    change (q, (d q).f (g.componentInteriorMap i x)) ∈ K
    rw [h q hq]; exact v q hq i x⟩

lemma smoothEmbeddingFamily (h : AssemblesMaps g s e d) (k : DisjointFamily A s e) :
    SmoothEmbeddingFamily A s d := by
  rintro ⟨q, y⟩ hq
  obtain ⟨i, x, rfl⟩ := g.core.cover y
  have r := componentInteriorMap_localDiffeoAt g i x
  have a : FiberwiseDiffeoAt A (Inner N) (Inner (L i)) (r.inv ∘ Prod.snd) s (q, g.componentInteriorMap i x) :=
    (r.localDiffeoAt_inv.smoothAt.comp (A := A.prod (Inner N))
      (x := (q, g.componentInteriorMap i x)) (f := Prod.snd) smoothAt_snd).fiber r.localDiffeoAt_inv hq
  refine (a.comp ((k.smoothEmbeddingFamily i).fiber hq)).smoothGermWithin.congr ?_
  filter_upwards [(continuous_snd.continuousWithinAt.eventually r.right),
    self_mem_nhdsWithin] with z m hz
  exact (h z.1 hz i _).symm.trans (congrArg (d z.1).f m)

lemma disjointFamily (h : AssemblesMaps g s e d) (k : DisjointFamily A s e) :
    DisjointFamily A s (sole ∘ d) :=
  ⟨fun _ => h.smoothEmbeddingFamily k, fun _ _ _ _ n => (n rfl).elim⟩

lemma scan (h : AssemblesMaps g s e d) (hp : p ∈ s) (w : FrameField M) (i) :
    pullFrame (Inner (L i)) (g.componentInteriorMap i) (pullFrame (Inner N) (d p).f w) =
    pullFrame (Inner (L i)) (e p i).f w := by
  funext x
  rw [(componentInteriorMap_localDiffeoAt g i x).smoothAt.pullFrame_comp (place_here _ _).smoothAt,
    show (d p).f ∘ g.componentInteriorMap i = _ from funext (h p hp i)]

private lemma eventually_joint [Finite I] (g : Manifold.Collars.CollaredDecomposition L N)
    {R : N.inside.X → Prop}
    (h : ∀ i, ∀ᶠ x in cocompact (L i).inside.X, R (g.componentInteriorMap i x)) :
    ∀ᶠ y in cocompact N.inside.X, R y := by
  choose K c sub using fun i => mem_cocompact.mp (h i)
  refine mem_of_superset (isCompact_iUnion (fun i =>
    (c i).image (g.core_open i).continuous)).compl_mem_cocompact ?_
  intro y hy
  obtain ⟨i, x, rfl⟩ := g.core.cover y
  exact sub i (show x ∉ K i from fun m => hy (mem_iUnion.mpr ⟨i, x, m, rfl⟩))

lemma pullbackAgreesAtInfinity [Finite I] (h : AssemblesMaps g s e d)
    {w : A.X → FrameField M} {t : ∀ i, WeightedTangle.Boundary (L i)}
      {r : WeightedTangle.Boundary N}
    (u : AssemblesObjects g t r) (x : ∀ i, DecoratedTangle (t i))
    (n : ∀ i, PullbackAgreesAtInfinity s (t i) (slotFamily e i) w) :
    PullbackAgreesAtInfinity s r d w := by
  obtain ⟨y, m⟩ := u.sample x
  apply AgreesAtInfinity.mk y
  refine eventually_joint g ?_
  intro i
  filter_upwards [n i (x i)] with z hz q hq
  exact (componentInteriorMap_localDiffeoAt g i z).cancel.mp
    ((congrFun (h.scan hq _ i) z).trans ((hz q hq).trans (congrFun (m i) z).symm))

variable {w : A.X → Profile M} {t : ∀ i, WeightedTangle.Site (L i)} {r : WeightedTangle.Site N}

lemma portChart (h : AssemblesMaps g s e d) {i a f}
    (m : PortChart A s e w p i a f) :
    PortChart A s (sole ∘ d) w p () (transportPort g i a) f where
  fiber := m.fiber
  collar_eq := by
    filter_upwards [m.collar_eq, tendsto_fst self_mem_nhdsWithin] with y z hy
    rw [transportPort_half]
    exact (h y.1 hy i _).trans z
  oppositeHalf := by
    filter_upwards [m.oppositeHalf, self_mem_nhdsWithin] with y z hy o
    rw [comp_apply, h.exterior_eq (p := y.1) hy]
    exact z o
  through := m.through

lemma portConditions (h : AssemblesMaps g s e d) (u : AssemblesPorts g t r)
    (k : PortConditions A s t e w) :
    PortConditions A s (fun _ => r) (sole ∘ d) w where
  hasPortChart q hq _ j := by
    obtain ⟨i, a, eq⟩ := u.outer j
    obtain ⟨f, m⟩ := k.hasPortChart q hq i a
    rw [eq]
    exact ⟨_, h.portChart m⟩
  clear q hq c cn x hx hot := by
    rw [comp_apply, h.exterior_eq hq] at hx
    rcases k.clear q hq c cn x hx hot with v | ⟨i,a,f,m,eq⟩
    · left
      filter_upwards [v, self_mem_nhdsWithin] with z vz zs
      rw [comp_apply, h.exterior_eq (p := z.1) zs]; exact vz
    · right
      obtain ⟨j, p⟩ := u.inner i a
      exact ⟨(), j, f, p ▸ h.portChart m, eq⟩

lemma extendibleAtPorts [Finite I] [Nonempty I] (h : AssemblesMaps g s e d)
    (u : AssemblesPorts g t r) {b : WeightedTangle.Site M}
    (k : ExtendibleAtPorts A s t b e w) :
    ExtendibleAtPorts A s (fun _ => r) b (sole ∘ d) w where
  portConditions := h.portConditions u k.portConditions
  extension c :=
    let a := k.extension c
    { disjointFamily := h.disjointFamily a.disjointFamily
      tail := a.tail
      regularFamily := fun q hq => by rw [comp_apply,h.exterior_eq hq]; exact a.regularFamily q hq
      nest := fun _ => h.pullbackAgreesAtInfinity (u.cl c) (fun i => (t i).realizable.choose c) a.nest }
  compactlyContained := h.compactlyContained k.compactlyContained
  finiteColors := k.finiteColors
  inside _ :=
    let i := Classical.arbitrary I
    (k.inside i).map (g.componentInteriorMap i)

end AssemblesMaps

open Manifold.Cutting Manifold.TangentOrientation in
lemma choose_pos {n : ℕ} {A B : OpenManifold n} (u : Orientation.Field A) (v : Orientation.Field B)
    {f : A.X → B.X} {x} (h : LocalDiffeoAt A B f x) :
    Manifold.Orientation.PreservesOrientationAt u v f x ∨
      Manifold.Orientation.PreservesOrientationAt u v.neg f x := by
  have r : A.atlas.LocalDiffeoAt B.atlas f x := h
  rcases Orientation.eq_or_eq_neg (map (AtlasOrientation.derivativeEquiv r) n (u.field x))
    (v.field (f x)) (by rw [Fintype.card_fin, B.atlas.dim]) with e|e
  · exact .inl ⟨r, e⟩
  · exact .inr ⟨r, e⟩

lemma mark_port {t : WeightedTangle.Boundary M} {x} (hx : x ∈ TangleCategory.support (BoundaryFrame t)) {k : ℝ}
    (hk : k ≠ 0) :
    ∃ a : Port M, a.center = x ∧ a.weight = k ∧
      pullFrame (Manifold.Collars.euclidean 2).toOpenManifold a.chart (BoundaryFrame t) 0 =
        .id ℝ Plane := by
  obtain ⟨f, s, g⟩ := (t.boundary.compatible x).regularFrame
  have hz : f x = 0 := g.self_of_nhds.1.mpr hx
  obtain ⟨surj, hf⟩ := g.self_of_nhds.2 hx
  have h := s.localDiffeoAt_surjective (hf.symm ▸ surj) rfl
  have hi : LocalDiffeoAt (Manifold.Collars.euclidean 2).toOpenManifold M.bd h.inv 0 := by rw [← hz]; exact h.localDiffeoAt_inv
  have h0 : h.inv 0 = x := by rw [← hz,h.at_inv]
  have j : pullFrame (TangleCategory.Euclidean 2) h.inv (BoundaryFrame t) 0 = .id ℝ _ := by
    have s' : SmoothAt M.bd (TangleCategory.Euclidean 2) f (h.inv (f x)) := by rw [h.at_inv]; exact s
    have e := (s'.d_comp h.localDiffeoAt_inv.smoothAt).symm.trans ((d_congr h.right).trans d_id)
    change _ = BoundaryFrame t x at hf
    rw [h.at_inv, hf] at e
    rw [← hz, pullFrame_eq, h.at_inv]
    exact e
  rcases choose_pos (Manifold.Collars.euclidean 2).orientation M.orientedBoundary.orientation hi with p|p
  · exact ⟨⟨k, hk, h.inv, true, p⟩, h0, rfl, j⟩
  · exact ⟨⟨k, hk, h.inv, false, p⟩, h0, rfl, j⟩

lemma mono_slot {k : ℝ} (hk : k ≠ 0) {t : WeightedTangle.Boundary M}
    (viable : Nonempty (DecoratedTangle t)) :
    ∃ r : WeightedTangle.Site M, r.boundary = t ∧ r.fiber = boundarySlice k t ∧
      SingleWeight k r := by
  let D := TangleCategory.support (BoundaryFrame t)
  choose a center wt mark using fun x : D => mark_port x.prop hk
  have : Finite D := (show D.Finite by
    change (TangleCategory.support t.boundary.points.w).Finite
    rw [spot_support]
    exact t.boundary.points.sites.finite_toSet)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin D
  have s : boundarySlice k t k = t := ite_eq_left rfl
  have law := single_law k t
  let r : WeightedTangle.Site M := {
    boundary := t
    fiber := boundarySlice k t
    mergesWeights := law.mergesWeights
    count := n
    port := a ∘ f.symm
    injective_center := fun i j e => f.symm.injective (Subtype.ext
      ((center _).symm.trans (e.trans (center _))))
    marked i := by rw [comp_apply,wt,s]; exact mark _
    covers c _ x hx := by
      obtain rfl : c = k := by_contradiction fun m => hx (congrFun (law.more c m) x)
      rw [s] at hx
      refine ⟨f ⟨x, hx⟩, ?_⟩
      rw [comp_apply, f.symm_apply_apply]
      exact ⟨wt _, center _⟩
    realizable :=
      let u := law.supportedAt viable.some
      ⟨_, u.disjointWeights, u.finiteWeights⟩ }
  exact ⟨r, rfl, rfl, law.more⟩

end

end OAI.Geometry.Skein.FramedInsertion

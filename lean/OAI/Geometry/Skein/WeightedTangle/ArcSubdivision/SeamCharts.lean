import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.DoubledChamber

/-!
Seam charts identify the weighted TangleCategory.support near a port with an oriented axis in the doubled chamber.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision

variable {P : Topology.Prism} {p : P} {X : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.CollaredPiece 2}

private theorem eventually_forall_on_prism {Y : Type} {l : Filter Y} {r : Y → P → Prop}
    (h : ∀ᶠ t in Topology.AffinePlot.cover P.s, ∀ᶠ y in l, ∀ p : P, p.val ∈ t.v → r y p) :
    ∀ᶠ y in l, ∀ p, r y p := by
  obtain ⟨s, k, a, e⟩ := Topology.AffinePlot.cover_finite P.cell h
  filter_upwards [(eventually_all_finite k).mpr a] with y j p
  obtain ⟨t, ht, i⟩ := mem_iUnion₂.mp (e.ge p.property)
  exact j _ ht p i

section Set

variable {s : P → WeightedTangle.Boundary M} {a : ∀ p, DecoratedTangle (s p)}

lemma lim_far (h : DecoratedTanglePlot a) :
    ∀ᶠ y in atInfinity M, ∀ p, frame (a p) y = 0 := by
  apply eventually_forall_on_prism
  filter_upwards [h] with t ht
  obtain ⟨r, e⟩ := exists_retract t.cell.nonempty
  filter_upwards [(ht r e).trivialAtInfinity] with y hy p i
  rw [← fixPiece t e p i]
  exact congrArg Fiber.frame (hy _ i)

lemma lim_dot (h : DecoratedTanglePlot a) :
    ∀ᶠ y in cocompact M.bd.X, ∀ p, BoundaryFrame (s p) y = 0 := by
  apply eventually_forall_on_prism
  filter_upwards [h] with t ht
  obtain ⟨r, e⟩ := exists_retract t.cell.nonempty
  filter_upwards [(ht r e).background.boundary.trivialAtInfinity] with y hy p i
  rw [← fixPiece t e p i]
  exact congrArg Fiber.frame (hy _ i).2

lemma lim_edge (h : DecoratedTanglePlot a) :
    ∀ᶠ y in nearBoundary M, ∀ p, BoundaryFrame (s p) y.1 = 0 → frame (a p) (M.body.innerCollar y) =
      0 := by
  apply eventually_forall_on_prism
  filter_upwards [h] with t ht
  obtain ⟨r, e⟩ := exists_retract t.cell.nonempty
  filter_upwards [(ht r e).collar] with y hy p i
  rw [← fixPiece t e p i]
  intro g
  apply (LocalDiffeoAt.cancel (A := CollarDomain M) (B := Inner M) (b := frame _)
      (M.body.innerCollar_local y) (b' := 0)).mp
  erw [(MatchesBoundary.sep.mp (hy _ i)).1, pullFrame_mono (b' := 0) g, pullFrame_zero]

def axisSet {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) : Set M.X :=
  M.interiorInclusion '' TangleCategory.support (frame x) ∪ M.body.collar.boundary '' TangleCategory.support (BoundaryFrame s)

lemma axis_in {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) (y) :
    M.interiorInclusion y ∈ axisSet x ↔ frame x y ≠ 0 := by
  constructor
  · rintro (⟨z,k,e⟩|⟨z,_,e⟩)
    · exact M.body.inner.open_emb.injective e ▸ k
    exact (M.body.inner_not_boundary y ⟨z, e⟩).elim
  exact fun h => Or.inl ⟨_, h, rfl⟩

lemma axis_bd {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) (y) :
    M.body.collar.boundary y ∈ axisSet x ↔ BoundaryFrame s y ≠ 0 := by
  constructor
  · rintro (⟨z,_,e⟩|⟨z,k,e⟩)

    · exact (M.body.inner_not_boundary z ⟨y, e.symm⟩).elim
    exact M.body.collar.isClosedEmbedding_boundary.injective e ▸ k
  exact fun h => Or.inr ⟨_, h, rfl⟩

lemma body_cases (x : M.X) :
    (∃ y, M.interiorInclusion y = x) ∨ ∃ y, M.body.collar.boundary y = x :=
  open Classical in if h : x ∈ range M.body.collar.boundary then .inr h else .inl
    ((M.body.mem_inner_iff x).mpr h)

theorem closed_axis (h : DecoratedTanglePlot a) :
    IsClosed {z : P × M.X | z.2 ∈ axisSet (a z.1)} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
  rintro ⟨p, x⟩ (k : x ∉ axisSet (a p))
  rw [← mem_nhds_iff]
  rcases body_cases x with ⟨y,rfl⟩|⟨y,rfl⟩
  · erw [← (IsOpenEmbedding.id.prodMap M.body.inner.open_emb).map_nhds_eq (p, y)]
    rw [mem_map]
    rw [axis_in, not_not] at k
    exact (absent_act h k).mono fun z e => not_congr (axis_in (a z.1) z.2) |>.mpr (not_not.mpr e)
  obtain ⟨d, hd⟩ := lim_edge h
  let z₀ : Half := ⟨0, by constructor <;> norm_num⟩
  erw [← (IsOpenEmbedding.id.prodMap M.body.collar.emb).map_nhds_eq (p, y, z₀)]
  rw [mem_map]
  rw [axis_bd, not_not] at k
  have j := absent_sig h.background k
  have dp : z₀.val < d.val := d.property.1
  filter_upwards [
    (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually j,
    continuous_snd.snd.subtype_val.continuousAt.eventually (gt_mem_nhds dp)]

    with ⟨q, x, t⟩ u dt
  change M.body.collar.map (x, t) ∉ axisSet (a q)
  rcases t.property.1.eq_or_lt with e|e
  · have : t = z₀ := Subtype.ext e.symm
    subst t
    exact (not_congr (axis_bd (a q) x)).mpr (not_not.mpr u)
  let t' : OpenUnit := ⟨_, e, t.property.2⟩
  change M.body.collar.inside (x, t') ∉ _
  erw [← M.body.map_innerCollar (x, t'), axis_in, not_not]
  exact hd (x, t') dt q u

theorem compact_axis (h : DecoratedTanglePlot a) :
    IsCompact {z : P × M.X | z.2 ∈ axisSet (a z.1)} := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  obtain ⟨K, hK, u⟩ := (eventually_atInfinity _ _).mp (lim_far h)
  obtain ⟨S, hS, v⟩ := mem_cocompact.mp (lim_dot h)
  refine (isCompact_univ.prod (hK.union
    (hS.image M.body.collar.isClosedEmbedding_boundary.continuous))).of_isClosed_subset (closed_axis h) ?_
  rintro ⟨p, x⟩ k
  refine ⟨mem_univ _, ?_⟩
  rcases k with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
  · exact Or.inl (by_contradiction fun m => hy (u _ m p))
  exact Or.inr ⟨_, by_contradiction (fun m => hy (v m p)), rfl⟩

end Set

variable {s : P → WeightedTangle.Site M}

lemma finite_runs (h : SitePlot s) : {u | IsPortSection s u}.Finite := by
  refine (finite_range (h.portSection (p := P.point))).subset ?_
  rintro u ⟨j, f, e⟩
  exact ⟨j _, funext fun p => Eq.trans
    (congrArg (s p).port (Fin.ext (b := j p) (f P.point p))) (e p).symm⟩

lemma seed_port (h : SitePlot s) {p c x} (c0 : c ≠ 0)
    (k : BoundaryFrame ((s p).fiber c) x ≠ 0) :

    ∃ u, IsPortSection s u ∧ (u p).weight = c ∧ (u p).center = x := by
  obtain ⟨i, rfl, rfl⟩ := (s p).covers c c0 x k
  exact ⟨_, h.portSection_runs i, rfl, rfl⟩

def weightedEnds {s : WeightedTangle.Site M} (x : ColoredTangle s) :=
  {y : M.X | ∃ c, c ≠ 0 ∧ y ∈ axisSet (x.fiber c)}

theorem compact_weightedEnds {x : ∀ p, ColoredTangle (s p)} (sok : SitePlot s)
    (h : ColoredTanglePlot x) :
    IsCompact {z : P × M.X | z.2 ∈ weightedEnds (x z.1)} := by
  let S := {u | IsPortSection s u}
  let T := (fun u => (u P.point).weight) '' S ∪ _root_.Function.support (fun c q => (x q).profile c)
  have ft : T.Finite := ((finite_runs sok).image _).union h.2
  have key : ∀ c p y, c ≠ 0 → y ∈ axisSet ((x p).fiber c) → c ∈ T := by
    rintro c p y nc (⟨_,k,_⟩|⟨_,k,_⟩)
    · exact Or.inr fun m => k (congrFun (congrFun m p) _)
    obtain ⟨u, r, rfl, _⟩ := seed_port sok nc k
    exact Or.inl ⟨u, r, ((r.plot sok).1 _ _).1⟩
  convert (ft.sdiff (t := {0})).isCompact_biUnion (fun c _ => compact_axis (h.1 c)) using 1
  ext z
  rw [mem_iUnion₂]
  exact ⟨fun ⟨c, n, k⟩ => ⟨c, ⟨key _ _ _ n k, n⟩, k⟩, fun ⟨c, ⟨_, n⟩, k⟩ => ⟨c, n, k⟩⟩

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {t : P → ∀ i, WeightedTangle.Site (L i)}

def WeightedSupport {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (A : ColoredOp t s) (x) :=
  ∃ c, c ≠ 0 ∧ A.profile c x ≠ 0

lemma WeightedSupport.exterior {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {A : ColoredOp t s} {x}
    (h : WeightedSupport A x) : x ∈ Exterior A.placements :=
  by_contradiction fun n => h.choose_spec.2 (A.erased _ n)

variable (B : DoubledChamber M X) (A : ∀ p, ColoredOp (t p) (s p))

def extendedSupport : Set (P × X.X) :=
  {z | (∃ x, WeightedSupport (A z.1) x ∧ B.e.f x = z.2) ∨
    (∃ v, IsPortSection s v ∧ B.edge (v z.1).center = z.2)}

lemma weightedSupport_in {x} :
    (p, B.e.f x) ∈ extendedSupport B A ↔ WeightedSupport (A p) x := by
  constructor
  · rintro (⟨y,h,e⟩|⟨_,_,e⟩)
    · exact B.e.embedding.injective e ▸ h
    exact (B.edge_away _ ⟨_, e.symm⟩).elim
  exact fun h => Or.inl ⟨_, h, rfl⟩

lemma weightedSupport_bd {y} :
    (p, B.edge y) ∈ extendedSupport B A ↔ ∃ v, IsPortSection s v ∧ (v p).center = y := by
  constructor
  · rintro (⟨_,_,e⟩|⟨v,h,e⟩)

    · exact (B.edge_away _ ⟨_, e⟩).elim
    exact ⟨v, h, B.edge_emb.injective e⟩
  rintro ⟨v, h, rfl⟩
  exact Or.inr ⟨v, h, rfl⟩

lemma weightedSupport_range {z} (h : z ∈ extendedSupport B A) : z.2 ∈ range B.split.j := by
  rcases h with ⟨_,_,e⟩|⟨_,_,e⟩
  · exact ⟨_, (B.e_f _).symm.trans e⟩
  exact ⟨_, e⟩

variable {A}

/-- Open slots jointly. -/
lemma isOpen_placementRange (h : ColoredOpPlot A) (i) :
    IsOpen {z : P × M.inside.X | z.2 ∈ range ((A z.1).placements i).f} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, y⟩ ⟨x, e⟩
  dsimp only at e
  subst y
  exact (h.slot i p x).lift ((A p).localDiffeoAt i _) (.of_forall fun _ => ⟨_, rfl⟩)

lemma isOpen_compl_exterior (h : ColoredOpPlot A) :
    IsOpen {z : P × M.inside.X | z.2 ∉ Exterior (A z.1).placements} := by
  convert isOpen_iUnion (isOpen_placementRange h) using 1
  ext z
  simp only [mem_ofPred, Exterior, mem_compl_iff, not_not, mem_iUnion]

theorem compact_extendedSupport [Finite I] (h : ColoredOpPlot A) :
    IsCompact (extendedSupport B A) := by
  let a (p) (i) := ((h.dom i).realizable.choose p).toColoredTangle
  have k :=
    compact_weightedEnds h.cod (h.regularOp (a := a) fun i => (h.dom i).realizable.choose_spec)
  have j := k.image (continuous_id.prodMap B.j_emb.continuous)

  convert j.inter_right ((IsOpenEmbedding.id.prodMap B.e.embedding).isOpenMap _ (isOpen_compl_exterior h)).isClosed_compl using 1
  ext z
  constructor
  · rcases z with ⟨p, x⟩
    rw [extendedSupport, mem_ofPred]
    dsimp only
    rintro (⟨y,l,rfl⟩|⟨u,r,rfl⟩)
    · have hy := l.exterior
      obtain ⟨c, n, k⟩ := l
      refine ⟨⟨(p, M.interiorInclusion y), ⟨c, n, (axis_in _ _).mpr fun e =>
        k (((A p).exterior _ c hy).symm.trans e)⟩, Prod.ext rfl (B.e_f y).symm⟩, ?_⟩
      rintro ⟨z, hz, e⟩
      exact hz (((IsOpenEmbedding.id.prodMap B.e.embedding).injective (a₂ := (p, y)) e) ▸ hy)
    refine ⟨⟨(p, _), ⟨_, (u p).ne, (axis_bd _ _).mpr (r.seed p)⟩, rfl⟩, ?_⟩
    rintro ⟨_, _, e⟩
    exact B.edge_away _ ⟨_, congrArg Prod.snd e⟩
  rintro ⟨⟨⟨p, y⟩, ⟨c, n, k⟩, rfl⟩, f⟩
  dsimp only at k
  rcases body_cases y with ⟨x,rfl⟩|⟨z,rfl⟩
  · have hx : x ∈ Exterior (A p).placements := by
      by_contra m
      exact f ⟨(p, x), m, Prod.ext rfl (B.e_f _)⟩
    exact Or.inl ⟨x, ⟨c, n, fun e => (axis_in _ _).mp k
      (((A p).exterior _ c hx).trans e)⟩, B.e_f _⟩

  obtain ⟨u, r, _, rfl⟩ := seed_port h.cod n ((axis_bd _ _).mp k)
  exact Or.inr ⟨u, r, rfl⟩

abbrev Neighborhood (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  Set (P × M.inside.X)

def arcLocus (A : ∀ p, ColoredOp (t p) (s p)) (V : Neighborhood P M) : ArcLocus P X where
  support := extendedSupport B A
  admissibleRegion := Prod.map id B.e.f '' {z | z ∈ V ∧ z.2 ∈ Exterior (A z.1).placements}
  profile p d := pushFrame B.e ((A p).profile d)

variable {V : Neighborhood P M}

lemma isAdapted (k : ChartFamily P X) {c z y} (n : c ≠ 0) (j : OrientedChart X k p z)
    (r : MatchesAxis (arcLocus B A V).profile c k (p, z)) (e : k p z = B.e.f y)
    (m : y ∈ Exterior (A p).placements) (v : (p, y) ∈ V) :
    (arcLocus B A V).IsAdapted c k (p, z) := by
  refine ⟨⟨(p, y), ⟨v, m⟩, Prod.ext rfl e.symm⟩, r, ?_⟩
  change (p, k p z) ∈ extendedSupport B A ↔ z.1 = 0
  rw [e, weightedSupport_in]
  have h (d) : (A p).profile d y ≠ 0 ↔ d = c ∧ z.1 = 0 := by
    rw [← r.frame j d, e]
    exact (place_here B.e y).same (congrFun (pushFrame_back _ _) y)
  exact ⟨fun ⟨_, _, k⟩ => ((h _).mp k).2, fun k => ⟨_, n, (h _).mpr ⟨rfl, k⟩⟩⟩

lemma inc_side (b : Bool) (z : HalfCollar) : (inc b z).2 ∈ side b := by
  cases b
  · exact z.2.property.1
  exact neg_neg_of_pos z.2.property.1

lemma owns_inc (k : ArcGerm P X) (b z) :
    k.owns (inc b z).2 ↔ b ∈ k.sides :=
  ⟨fun ⟨_, h, g⟩ => side_unique g (inc_side _ _) ▸ h,
    fun h => ⟨_, h, inc_side _ _⟩⟩

theorem good_cases {D : ArcLocus P X} {k : ArcGerm P X}
    (n : k.weight ≠ 0) (j : OrientedChart X k.chart p 0)
    (edge : ∀ᶠ z in 𝓝 (p, (0 : Plane)),
      ((z.1, k.chart z.1 (z.2, 0)) ∈ D.support ↔ z.2 = 0))
    (yes : ∀ b ∈ k.sides, ∀ᶠ z in halfGerm p, D.IsAdapted k.weight k.chart (z.1, inc b z.2))
    (no : ∀ b ∉ k.sides, ∀ᶠ z in halfGerm p, (z.1, k.chart z.1 (inc b z.2)) ∉ D.support) :
    D.Good k p := by
  refine ⟨n, j, halfGerm_merge ?_ ?_, halfGerm_merge ?_ ?_⟩
  · exact edge.mono fun _ e => e.trans (and_iff_left (Or.inl rfl)).symm
  · intro b
    by_cases h : b ∈ k.sides
    · exact (yes b h).mono fun _ e => e.2.2.trans
        (and_iff_left (Or.inr ((owns_inc k _ _).mpr h))).symm
    exact (no b h).mono fun _ e => iff_of_false e

      (fun a => h ((owns_inc k _ _).mp (a.2.resolve_left (side_ne (inc_side _ _)))))
  · exact .of_forall fun _ ⟨_, _, s⟩ => (side_ne s rfl).elim
  intro b
  by_cases h : b ∈ k.sides
  · exact (yes b h).mono fun _ e _ => e
  exact .of_forall fun _ e => (h ((owns_inc k _ _).mp e)).elim

structure SeamChart (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) where
  chart : ChartFamily P M.inside
  weight : ℝ

variable (A) in
/-- Oriented seam with nonzero wire. -/
structure AdmissibleSeam (p : P) (k : SeamChart P M) : Prop where
  seam : Seam A p k.chart k.weight
  orientedChart : OrientedChart M.inside k.chart p 0
  nz : k.weight ≠ 0

variable (A) in
def SeamChart.germ (p : P) (k : SeamChart P M) : ArcGerm P X :=
  ⟨k.weight,fun q => B.e.f ∘ k.chart q,{b | InExterior A p k.chart b}⟩

def SeamChart.center (k : SeamChart P M) (p : P) := k.chart p 0

lemma tendsto_tip (p : P) :
    Tendsto (fun z => (z.1, z.2, (0 : ℝ))) (𝓝 (p, (0 : Plane))) (𝓝 (p, (0 : PortCoordinates))) :=
  (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt

namespace AdmissibleSeam
variable {k : SeamChart P M}

lemma frame (h : AdmissibleSeam A p k) :
    ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), k.chart z.1 z.2 ∈ Exterior (A z.1).placements →
      ∀ d, ((A z.1).profile d (k.chart z.1 z.2) ≠ 0 ↔ d = k.weight ∧ z.2.1 = 0) := by

  filter_upwards [h.orientedChart.near, h.seam.through] with z j r m d
  exact MatchesAxis.frame (W := fun q => (A q).profile) (r m) j d

lemma cut (h : AdmissibleSeam A p k) : k.center p ∈ Exterior (A p).placements :=
  h.seam.cut.self_of_nhds

lemma center (h : AdmissibleSeam A p k) (d) :
    (A p).profile d (k.center p) ≠ 0 ↔ d = k.weight :=
  (h.frame.self_of_nhds h.cut d).trans (and_iff_left rfl)

lemma weightedSupport (h : AdmissibleSeam A p k) : WeightedSupport (A p) (k.center p) :=
  ⟨_, h.nz, (h.center _).mpr rfl⟩

lemma near_exterior (h : AdmissibleSeam A p k) :
    ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), k.chart z.1 z.2 ∈ Exterior (A z.1).placements →
      (z.1, k.chart z.1 z.2) ∈ V → (arcLocus B A V).IsAdapted k.weight (k.germ B A p).chart z := by
  filter_upwards [h.orientedChart.near, h.seam.through] with z j r m v
  exact isAdapted B _ h.nz (j.push B.e) ((j.matchesAxis_push B.e).mpr (r m)) rfl m v

theorem good (h : AdmissibleSeam A p k)
    (g : ∀ b, InExterior A p k.chart b →
      ∀ᶠ z in halfGerm p, (z.1, k.chart z.1 (inc b z.2)) ∈ V) :
    (arcLocus B A V).Good (k.germ B A p) p := by
  apply good_cases h.nz (h.orientedChart.push B.e)
  · filter_upwards [(tendsto_tip p).eventually h.frame, h.seam.cut] with z j m
    change ((_, B.e.f _) ∈ extendedSupport B A ↔ _)

    rw [weightedSupport_in]
    exact ⟨fun ⟨_, _, a⟩ => ((j m _).mp a).2, fun a => ⟨_, h.nz, (j m _).mpr ⟨rfl, a⟩⟩⟩
  · intro b (u : InExterior A p k.chart b)
    filter_upwards [(halfGerm_inc p b).eventually (h.near_exterior (V := V) B), u,
        g b u] with _ j m v
    exact j m v
  intro b e
  obtain ⟨i, u, _, s⟩ := (h.seam.sides b).resolve_left e
  filter_upwards [s.2.2] with z j
  change (_, B.e.f _) ∉ extendedSupport B A
  rw [weightedSupport_in, ← j]
  exact fun l => (A _).occupy i _ l.exterior

theorem resolvedTangle (h : AdmissibleSeam A p k)
    (fr : free A p (k.center p)) (v : V ∈ 𝓝 (p, k.center p)) :
    (arcLocus B A V).ResolvedTangle (k.germ B A p) p := by
  have m := h.orientedChart.plot.tendsto_graph.eventually fr
  refine ⟨h.nz, ⟨h.orientedChart.push B.e, ?_⟩,
    eq_univ_iff_forall.mpr fun b => (halfGerm_inc p b).eventually m⟩
  filter_upwards [h.near_exterior (V := V) B, m, h.orientedChart.plot.tendsto_graph v] with _ j r t
  exact j r t

end AdmissibleSeam

variable (A) in
def OutsideInputs (p : P) (u : P → Port M) :=
  ∀ᶠ z in halfGerm p, (u z.1).half z.2 ∈ Exterior (A z.1).placements

variable (A) in
def portSlot (p : P) (u : P → Port M) : ArcGerm P X :=
  ⟨(u p).weight,fun q => B.collarChart (u q),{b | b = (u p).out ∧ OutsideInputs A p u}⟩

lemma portSlot_center (A : ∀ p, ColoredOp (t p) (s p)) (p : P) (u : P → Port M) (q : P) :
    (portSlot B A p u).center q = B.edge (u q).center :=
  B.collarChart_zero _

lemma pushFrame_congr (y : M.inside.X) {w w'} (h : w y = w' y) :
    pushFrame B.e w (B.e.f y) = pushFrame B.e w' (B.e.f y) := by
  apply (place_here B.e y).cancel.mp
  rw [pushFrame_back, pushFrame_back, h]

theorem portSlot_good [Finite I] (h : ColoredOpPlot A) {u} (r : IsPortSection s u)
    (g : OutsideInputs A p u → ∀ᶠ z in halfGerm p, (z.1, (u z.1).half z.2) ∈ V) :
    (arcLocus B A V).Good (portSlot B A p u) p := by
  have pp := r.plot h.cod
  have j := B.orientedChart pp p
  have se (q z) : (portSlot B A p u).chart q (inc (u p).out z) = B.e.f ((u q).half z) := by
    rw [(pp.1 p q).2]
    exact B.collarChart_inc _ _
  apply good_cases (u p).ne j
  · have i := pp.2 p

    filter_upwards [i.tendsto_graph.eventually (r.locally_separated h.cod p),
      i.eventually_inj (u p).pos.regular (continuous_fst.continuousAt (x := (p, (0 : Plane))))
        continuous_snd.continuousAt tendsto_const_nhds] with ⟨q, x⟩ k e
    change ((_, B.collarChart (u q) (x, 0)) ∈ extendedSupport B A ↔ x = 0)
    rw [B.seam, weightedSupport_bd]
    constructor
    · rintro ⟨v, w, a⟩
      exact e (k _ (a ▸ w.seed q)).2
    rintro rfl
    exact ⟨u, r, rfl⟩
  · rintro _ ⟨rfl, v⟩
    have ok := h.regularOp (a := fun q i => ((h.dom i).realizable.choose q).toColoredTangle)
      fun i => (h.dom i).realizable.choose_spec
    filter_upwards [(halfGerm_inc p _).eventually j.near, v, g v,
        B.collarChart_matchesAxis r h.cod ok p]
      with ⟨q, z⟩ k m y ray
    refine isAdapted B _ (u p).ne k ?_ (se q z) m y
    intro d
    refine Eq.trans ?_ (ray d)
    apply pullFrame_mono
    erw [se q z]
    exact pushFrame_congr B _ ((A _).exterior _ _ m).symm
  intro b e
  by_cases same : b = (u p).out
  · subst b
    obtain ⟨i, w, _, a⟩ := ((h.clear p).output u r).resolve_left fun v => e ⟨rfl, v⟩
    filter_upwards [a.2.2] with z k
    rw [se, ← k]
    exact fun l => (A _).occupy i _ ((weightedSupport_in B A).mp l).exterior
  exact .of_forall fun z l => B.collarChart_wrong (u z.1) (by rwa [← (pp.1 p z.1).2]) _
    (weightedSupport_range B A l)

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle

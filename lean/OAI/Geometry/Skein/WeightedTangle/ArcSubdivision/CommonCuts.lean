import OAI.Geometry.Skein.WeightedTangle.DiskCuts

/-!
Finite covers by admissible seams give a common local refinement of compatible cuts.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open Subdivision
open Cylinder (PlacementPiecewiseSmooth)
open PortAction _root_.CategoryTheory

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {p : P}
  {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, RegularOp (t q) (s q)}
  {k g : SeamChart P M}

variable {R : LocalModels}

variable {V : Neighborhood P M} {X : Manifold.Collars.OrientedManifold 3} {τ : ArcGerm P X}
  {B : DoubledChamber M X}

lemma ArcLocus.ResolvedTangle.admissibleEnd (h : (arcLocus B (down A) V).ResolvedTangle τ p) :
    AdmissibleEnd A B p τ := by
  have : Nonempty M.inside.X := by
    obtain ⟨z, -⟩ := h.clear.isAdapted.self_of_nhds.1
    exact ⟨z.2⟩
  have left := leftInverse_invFun B.e.inj
  let k : SeamChart P M := ⟨fun q => invFun B.e.f ∘ τ.chart q, τ.weight⟩
  have rim : ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), τ.chart z.1 z.2 = B.e.f (k.chart z.1 z.2) ∧
      k.chart z.1 z.2 ∈ Exterior (down A z.1).placements := by
    filter_upwards [h.clear.isAdapted] with z w
    obtain ⟨⟨q, x⟩, ⟨-, m⟩, e⟩ := w.1
    obtain rfl : q = z.1 := congrArg Prod.fst e
    have eq : B.e.f x = _ := congrArg Prod.snd e
    rw [show k.chart z.1 z.2 = x from (congrArg _ eq.symm).trans (left x)]
    exact ⟨eq.symm, m⟩
  have g : uncurry τ.chart =ᶠ[𝓝 (p, (0 : PortCoordinates))]
      uncurry fun q => B.e.f ∘ k.chart q := rim.mono fun _ t => t.1
  have b : OrientedChart M.inside k.chart p 0 :=
    ⟨h.clear.orientedChart.plot.through (place_here B.e _) B.e.inj g,
     (B.e.preservesOrientation.pointwise _).of_comp_left B.e.inj (h.clear.orientedChart.congr g).pos⟩

  have side (i) : InExterior (down A) p k.chart i :=
    ((halfGerm_inc p i).eventually rim).mono fun _ t => t.2
  refine Or.inl ⟨k, ⟨?_, b, h.nz⟩, rfl, g,
    fun i => iff_of_true (by rw [h.sides]; trivial) (side i)⟩
  refine ⟨b.plot, b.localDiffeoAt, ((tendsto_tip p).eventually rim).mono (fun _ t => t.2), ?_,
    fun i => Or.inl (side i)⟩
  filter_upwards [h.clear.isAdapted, b.near, eventually_eventually_nhds.mpr g] with z w j e _
  exact (j.matchesAxis_push B.e (W := fun q => (down A q).profile)).mp
    (matchesAxis_congr e w.2.1)

lemma AdmissibleSeam.meetsSeam (h : AdmissibleSeam (down A) p k) (B : DoubledChamber M X) :
    MeetsSeam A B p (k.germ B (down A) p) k :=
  ⟨h, rfl, EventuallyEq.rfl, fun _ => Iff.rfl⟩

lemma MeetsSeam.near (h : MeetsSeam A B p τ k) (a : RegularOpPlot A) :
    ∀ᶠ q in 𝓝 p, MeetsSeam A B q τ k := by
  filter_upwards [h.admissibleSeam.near a,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (eventually_eventually_nhds.mpr h.spur),
    eventually_all.mpr (h.admissibleSeam.inExterior_near a)] with q b g s
  exact ⟨b, h.color, g, fun i => (h.sides i).trans (s i).symm⟩

lemma portSlot_near (B : DoubledChamber M X) (a : RegularOpPlot A) {u} (r : IsPortSection s u)
    (p : P) :
    ∀ᶠ q in 𝓝 p, portSlot B (down A) q u = portSlot B (down A) p u := by
  filter_upwards [outsideInputs_near (A := down A) a r p] with q h
  obtain ⟨e, d⟩ := (r.plot a.cod).1 q p
  rw [portSlot, portSlot, e, d, h]

lemma AdmissibleEnd.near (h : AdmissibleEnd A B p τ) (a : RegularOpPlot A) :
    ∀ᶠ q in 𝓝 p, AdmissibleEnd A B q τ := by
  rcases h with ⟨k,e⟩|⟨u,r,rfl⟩
  · exact (e.near a).mono fun _ z => Or.inl ⟨k, z⟩
  exact (portSlot_near B a r p).mono fun _ e => Or.inr ⟨u, r, e.symm⟩

lemma AdmissibleEnds.near {T} (h : AdmissibleEnds A B p T) (a : RegularOpPlot A) (f : T.Finite) :
    ∀ᶠ q in 𝓝 p, AdmissibleEnds A B q T := by
  filter_upwards [(eventually_all_finite f).mpr (fun τ m => (h.admissible τ m).near a),
    (eventually_all_finite (finite_runs a.cod)).mpr
      (fun _ r => portSlot_near B a r p)] with q l d
  exact ⟨l, fun u r => (d u r).symm ▸ h.ports u r⟩

lemma AdmissibleEnds.extends_ {S T bad} (h : AdmissibleEnds A B p S)
    (e : (arcLocus B (down A) V).Extends S T p bad) :
    AdmissibleEnds A B p T :=
  ⟨fun τ m => em (τ ∈ S) |>.elim (h.admissible τ) (fun n => (e.new τ m n).1.admissibleEnd),
    fun u r => e.sub (h.ports u r)⟩

def spots (K : Set (SeamChart P M)) (p : P) :=
  (fun k => k.center p) '' K

variable (A) in
structure FiniteSeamCover (p : P) (K : Set (SeamChart P M)) (V : Neighborhood P M) : Prop where
  finite : K.Finite
  sep : InjOn (fun k => k.center p) K
  braids : ∀ k ∈ K, AdmissibleSeam (down A) p k
  anchors : anchors (down A p) ⊆ spots K p
  coversOffCenters (x) : WeightedSupport (down A p) x → x ∉ spots K p → V ∈ 𝓝 (p, x)
  sides : ∀ k ∈ K, ∀ b, InExterior (down A) p k.chart b →
    ∀ᶠ z in halfGerm p, (z.1, k.chart z.1 (inc b z.2)) ∈ V
  ports : ∀ u, IsPortSection s u → OutsideInputs (down A) p u →
    ∀ᶠ z in halfGerm p, (z.1, (u z.1).half z.2) ∈ V

namespace FiniteSeamCover

variable (A B) in
def endGerms (p : P) (K : Set (SeamChart P M)) :=
  (fun k => k.germ B (down A) p) '' K ∪ portSlot B (down A) p '' {u | IsPortSection s u}

variable {K : Set (SeamChart P M)}

lemma endGerms_mem {x} : B.e.f x ∈ mark (endGerms A B p K) p ↔ x ∈ spots K p := by
  constructor
  · rintro ⟨τ,(⟨k,h,rfl⟩|⟨u,-,rfl⟩),e⟩
    · exact ⟨k, h, B.e.inj e⟩
    dsimp only at e; rw [portSlot_center] at e; exact (B.edge_away _ ⟨_, e.symm⟩).elim
  rintro ⟨k, m, rfl⟩
  exact ⟨_, Or.inl ⟨k, m, rfl⟩, rfl⟩

lemma admissibleEnds (z : FiniteSeamCover A p K V) : AdmissibleEnds A B p (endGerms A B p K) where
  admissible := by
    rintro _ (⟨k,m,rfl⟩|⟨u,r,rfl⟩)
    · exact Or.inl ⟨k, (z.braids k m).meetsSeam B⟩
    · exact Or.inr ⟨u, r, rfl⟩
  ports u r := Or.inr ⟨u, r, rfl⟩

variable [Finite I]

lemma admissibleCover (z : FiniteSeamCover A p K V) (a : RegularOpPlot A) (B : DoubledChamber M X) :
    (arcLocus B (down A) V).AdmissibleCover (endGerms A B p K) p where
  compact := compact_extendedSupport B a
  finite := (z.finite.image _).union ((finite_runs a.cod).image _)
  sep := by
    rintro _ (⟨k,m,rfl⟩|⟨u,r,rfl⟩) _ (⟨g,n,rfl⟩|⟨v,s,rfl⟩) e <;> dsimp only at e
    · rw [z.sep m n (B.e.inj e)]
    · rw [portSlot_center] at e
      exact (B.edge_away _ ⟨_, e⟩).elim
    · rw [portSlot_center] at e
      exact (B.edge_away _ ⟨_, e.symm⟩).elim
    · rw [portSlot_center, portSlot_center] at e
      rw [IsPortSection.eq r s (B.edge_emb.injective e)]
  good := by
    rintro _ (⟨k,m,rfl⟩|⟨u,r,rfl⟩)
    · exact (z.braids k m).good B (z.sides k m)
    · exact portSlot_good B a r (z.ports u r)
  other := by
    rintro x (⟨y,l,e⟩|⟨u,t,e⟩) n
    · dsimp only at l e
      subst x
      rw [endGerms_mem] at n
      obtain ⟨k, h, rfl⟩ := weightedSupport_admissibleSeam (A := down A) a (A p).disjointWeights l
      refine ⟨_, h.resolvedTangle B ?_ (z.coversOffCenters _ l n), rfl⟩
      by_contra j
      exact n (z.anchors ((anchor_iff a).mpr ⟨l, j⟩))
    · exact (n ⟨_, Or.inr ⟨u, t, rfl⟩, (portSlot_center ..).trans e⟩).elim

theorem works (z : FiniteSeamCover A p K V) (B : DoubledChamber M X) (a : RegularOpPlot A)
    {Y : Set M.inside.X} (y : Y.Finite) :
    ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (r : Q ⟶ P), (∀ q, r q ∈ U) →
      ∃ D : Subdivision.CutFamily arcModels (fun q => A (r q)),
        (∀ q x, x ∈ (arcPlacements D).region q → (r q, x) ∈ V) ∧
        (∀ q, ∀ k ∈ K, CutSeam D q (k.res r)) ∧
        (∀ q, r q = p → marks D q ∩ Y ⊆ spots K p) := by
  obtain ⟨T, e, ⟨N⟩⟩ := (z.admissibleCover a B).tile (y.image B.e.f)
  obtain ⟨U, u, F⟩ := N.realizedArcs
  have lands := ((z.admissibleEnds).extends_ e).near a e.admissible.finite
  have fish := (eventually_all_finite z.finite).mpr
    (fun k m => ((z.braids k m).meetsSeam B).near a)
  refine ⟨_, inter_mem u (inter_mem lands fish), ?_⟩
  intro Q r h
  obtain ⟨S⟩ := F r (fun q => (h q).1)
  obtain ⟨D, g, m, t⟩ := S.exists_arcCuts a (fun q => (h q).2.1)
  refine ⟨D, g, fun q k n => m q _ k (e.sub (Or.inl ⟨k, n, rfl⟩)) ((h q).2.2 k n), ?_⟩
  rintro q rfl x ⟨l, g⟩
  obtain ⟨τ, n, j⟩ := t q x l
  by_cases w : τ ∈ endGerms A B (r q) K
  · exact endGerms_mem.mp ⟨τ, w, j⟩
  · exact ((e.new τ n w).2 ⟨x, g, j.symm⟩).elim

end FiniteSeamCover

private lemma select {Z : Set M.inside.X} (f : Z.Finite) {H : SeamChart P M → Prop}
    (h : ∀ x ∈ Z, ∃ k, H k ∧ k.center p = x) :
    ∃ K : Set (SeamChart P M), K.Finite ∧
      InjOn (fun k => k.center p) K ∧ (∀ k ∈ K, H k) ∧ spots K p = Z := by
  have := f.to_subtype
  choose k w e using fun x : Z => h x.val x.prop
  refine ⟨range k, finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t
    exact congrArg k (Subtype.ext (((e x).symm.trans t).trans (e y)))
  · rintro _ ⟨_, rfl⟩; exact w _
  · exact le_antisymm (image_subset_iff.mpr (range_subset_iff.mpr fun x =>
      show (k x).center p ∈ Z from (e x).symm ▸ x.prop))
      (fun x m => ⟨_, mem_range_self ⟨x, m⟩, e _⟩)

lemma plain_finiteSeamCover {K : Set (SeamChart P M)} (f : K.Finite)
    (sep : InjOn (fun k => k.center p) K)
    (b : ∀ k ∈ K, AdmissibleSeam (down A) p k) (e : spots K p = anchors (down A p)) :
    FiniteSeamCover A p K univ :=
  ⟨f, sep, b, e.ge, fun _ _ _ => univ_mem,
    fun _ _ _ _ => .of_forall fun _ => trivial, fun _ _ _ => .of_forall fun _ => trivial⟩

variable [Finite I]
variable {Y : Set M.inside.X}

lemma local_localPlot (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P) :
    ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (r : Q ⟶ P), (∀ q, r q ∈ U) →
      Nonempty (Subdivision.CutFamily arcModels (fun q => A (r q))) := by
  obtain ⟨K, f, s, b, e⟩ := select (finite_anchors (down A p)) (fun _ => anchor_admissibleSeam a)
  obtain ⟨U, u, F⟩ := (plain_finiteSeamCover f s b e).works B a finite_empty
  exact ⟨U, u, fun r h => (F r h).nonempty⟩

lemma fresh_localPlot (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P)
    (G : SeamSystem (down A)) (y : Y.Finite) :
    ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (r : Q ⟶ P), (∀ q, r q ∈ U) →
      ∃ D : Subdivision.CutFamily arcModels (fun q => A (r q)), seamSystem D = G.res r ∧
        ∀ q, r q = p → marks D q ∩ Y ⊆ anchors (down A p) := by
  obtain ⟨K, f, s, b, e⟩ := select (finite_anchors (down A p)) (fun _ => G.cover)
  obtain ⟨U, u, F⟩ :=
    (plain_finiteSeamCover f s (fun k m => G.admissibleSeam (b k m)) e).works B a y
  have near : ∀ᶠ q in 𝓝 p, ∀ x ∈ anchors (down A q),
      ∃ k ∈ K, G.has q k ∧ k.center q = x := by
    apply termPath a
    intro x m
    obtain ⟨k, n, h⟩ := e.ge m
    exact ⟨k, G.admissibleSeam (b k n), h, (G.near (b k n)).mono fun _ j => ⟨k, n, j, rfl⟩⟩
  refine ⟨_, inter_mem u near, ?_⟩
  intro Q r h
  obtain ⟨D, -, g, j⟩ := F r (fun q => (h q).1)
  rw [e] at j
  refine ⟨D, seamSystem_eq D ?_, j⟩
  rintro q _ ⟨k, b, t⟩
  obtain ⟨l, m, n, d⟩ := (h q).2 _ (G.anchor b)
  exact (g q l m).congr (((G.sameGerm n b d).res r).trans t)

def Agree (p : P) (D E : Subdivision.CutFamily R A) :=
  ∀ k g, CutSeam D p k → CutSeam E p g → k.center p = g.center p → SameGerm p k g

namespace Agree
variable {D E F : Subdivision.CutFamily R A}

omit [Finite I] in
lemma refl : Agree p D D := fun _ _ => CutSeam.sameGerm

omit [Finite I] in
lemma symm (h : Agree p D E) : Agree p E D :=
  fun _ _ m n e => (h _ _ n m e.symm).symm

omit [Finite I] in
lemma sub (h : Agree p E F) (f : Finer D E) : Agree p D F :=
  fun _ _ m => h _ _ (f.cutSeam _ _ m)

lemma of_intersection_subset (e : seamSystem D = seamSystem E)
    (h : marks D p ∩ marks E p ⊆ anchors (down A p)) : Agree p D E := by
  intro k g m n t
  have w := h ⟨m.marks, t.symm ▸ n.marks⟩
  exact (seamSystem E).sameGerm
    (show (seamSystem E).has p k from e ▸ (⟨m, w⟩ : (seamSystem D).has p k)) ⟨n, t ▸ w⟩ t

end Agree

lemma preconnected_box : PreconnectedSpace Manifold.Collars.planeCylinder.inside.X := by
  have a : PreconnectedSpace Manifold.Collars.DiskPoint :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : Plane) 1).isPreconnected
  have b := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1))
  exact inferInstanceAs (PreconnectedSpace (Manifold.Collars.DiskPoint × Ioo (-1 : ℝ) 1))

variable {D E : Subdivision.CutFamily arcModels A}

omit [Finite I] in
lemma finer_region (sub : ∀ p, (arcPlacements E).region p ⊆ (arcPlacements D).region p)
    (h : ∀ p k, CutSeam D p k → CutSeam E p k) :
    Finer D E := by
  refine ⟨?_, h⟩
  intro i
  let hit (j) (z : P × Manifold.Collars.planeCylinder.inside.X) :=
    ((arcPlacements E).site i z.1).f z.2 ∈ range ((arcPlacements D).site j z.1).f
  have hits (z) : ∃ j, hit j z :=
    mem_iUnion.mp (sub _ ((arcPlacements E).region_mem _ _ _))
  have near (j z) (m : hit j z) : ∀ᶠ y in 𝓝 z, hit j y :=
    ((((arcPlacements_ready E).plot i).piecewiseSmoothAt _ _).tendsto_graph.eventually ((arcPlacements_ready D).open m))

  obtain ⟨j, m⟩ := hits (P.point, (arcModels.nonempty_interior (E.idx.key i)).some)
  have := preconnected_box
  have := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  have cl : IsClopen {z | hit j z} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      obtain ⟨k, t⟩ := hits z
      exact (near k z t).mono fun _ g =>
        disjoint_left.mp ((arcPlacements_ready D).disjoint_ranges _ (show k ≠ j from fun e => hz (e ▸ t))) g
    · exact isOpen_iff_mem_nhds.mpr fun z => near j z
  exact ⟨j, fun q => range_subset_iff.mpr fun x =>
    (eq_univ_iff_forall.mp (cl.eq_univ ⟨_, m⟩)) (q, x)⟩

def ArcRegion (D : Subdivision.CutFamily R A) : Neighborhood P M :=
  {z | z.2 ∈ (arcPlacements D).region z.1}

structure MatchesMarkedSeams (p : P) (K : Set (SeamChart P M)) (D : Subdivision.CutFamily R A) :
    Prop where
  hits : marks D p ⊆ spots K p
  matchesMarked : ∀ k ∈ K, k.center p ∈ marks D p → CutSeam D p k

variable {K : Set (SeamChart P M)}

lemma MatchesMarkedSeams.near (h : MatchesMarkedSeams p K D) :
    ∀ᶠ q in 𝓝 p, ∀ g, CutSeam D q g → ∃ k ∈ K, SameGerm q k g := by
  apply cutSeam_termPath D
  · rintro _ _ _ ⟨k, m, e⟩ t
    exact ⟨k, m, e.trans t⟩
  · intro g n
    obtain ⟨k, m, e⟩ := h.hits n.marks
    dsimp only at e
    exact ((h.matchesMarked k m (e.symm ▸ n.marks)).sameGerm n e).near.mono fun _ t => ⟨k, m, t⟩

lemma MatchesMarkedSeams.finiteSeamCover (h : MatchesMarkedSeams p K D) (f : K.Finite)
    (sep : InjOn (fun k => k.center p) K)
    (b : ∀ k ∈ K, AdmissibleSeam (down A) p k) :
    FiniteSeamCover A p K (ArcRegion D) where
  finite := f
  sep := sep
  braids := b
  anchors := (marked_anchors D).trans h.hits
  coversOffCenters x l n := by
    obtain ⟨_, r⟩ := mem_iUnion.mp (show x ∈ (arcPlacements D).region p from
      not_not.mp fun m => n (h.hits ((marks_iff D).mpr ⟨l, m⟩)))
    exact ((arcPlacements_ready D).open r).mono fun _ t => mem_iUnion.mpr ⟨_, t⟩

  sides k m i u := by
    by_cases s : k.center p ∈ (arcPlacements D).region p
    · obtain ⟨j, r⟩ := mem_iUnion.mp s
      exact (((b k m).orientedChart.plot.tendsto_graph.comp (halfGerm_inc p i)).eventually
        ((arcPlacements_ready D).open r)).mono fun _ t => mem_iUnion.mpr ⟨_, t⟩
    have n := h.matchesMarked k m ((marks_iff D).mpr ⟨(b k m).weightedSupport, s⟩)
    obtain ⟨j, d, t⟩ := n.locked.exists_meeting i u
    exact t.2.2.mono fun _ e => mem_iUnion.mpr ⟨j, _, e⟩
  ports u r v := by
    obtain ⟨j, d, t⟩ := (perfect D).fill p u r v
    exact t.2.2.mono fun _ e => mem_iUnion.mpr ⟨j, _, e⟩

omit [Finite I] in
lemma FiniteSeamCover.inter {W} (v : FiniteSeamCover A p K V) (w : FiniteSeamCover A p K W) :
    FiniteSeamCover A p K (V ∩ W) :=
  ⟨v.finite, v.sep, v.braids, v.anchors,
   fun x l n => inter_mem (v.coversOffCenters x l n) (w.coversOffCenters x l n),
   fun k m i n => (v.sides k m i n).and (w.sides k m i n),
   fun u r n => (v.ports u r n).and (w.ports u r n)⟩

omit [Finite I] in
lemma fine_by {r : Q ⟶ P} {F : Subdivision.CutFamily arcModels (fun q => A (r q))}
    (s : ∀ q x, x ∈ (arcPlacements F).region q → (r q, x) ∈ ArcRegion D)
    (n : ∀ q, ∀ k ∈ K, CutSeam F q (k.res r))
    (h : ∀ q g, CutSeam D (r q) g → ∃ k ∈ K, SameGerm (r q) k g) :
    Finer (D.res r) F := by
  apply finer_region s
  intro q l m
  obtain ⟨g, v, t⟩ := m.source r
  obtain ⟨k, w, e⟩ := h q g v
  exact (n q k w).congr ((e.res r).trans t)

omit [Finite I] in
lemma Agree.force (w : Agree p D E) (n : CutSeam D p k) (m : k.center p ∈ marks E p) :
    CutSeam E p k := by
  obtain ⟨g, t, e⟩ := marked E m
  exact t.congr (w.symm _ _ t n e)

theorem common_localPlot (B : DoubledChamber M X) (a : RegularOpPlot A) (w : Agree p D E)
    (y : Y.Finite) :
    ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (r : Q ⟶ P), (∀ q, r q ∈ U) →
      ∃ F : Subdivision.CutFamily arcModels (fun q => A (r q)),
        Finer (D.res r) F ∧ Finer (E.res r) F ∧
        ∀ q, r q = p → marks F q ∩ Y ⊆ marks D p ∪ marks E p := by
  obtain ⟨K, f, s, g, e⟩ := select ((marks_finite D p).union (marks_finite E p))
    (H := fun k => CutSeam D p k ∨ CutSeam E p k) (p := p) (by
      rintro _ (m|m)
      · obtain ⟨k, h, v⟩ := marked D m
        exact ⟨k, Or.inl h, v⟩
      obtain ⟨k, h, v⟩ := marked E m
      exact ⟨k, Or.inr h, v⟩)
  have d : MatchesMarkedSeams p K D :=
    ⟨fun _ m => e.ge (Or.inl m), fun k m x =>
      (g k m).elim id (fun h => w.symm.force h x)⟩
  have j : MatchesMarkedSeams p K E :=
    ⟨fun _ m => e.ge (Or.inr m), fun k m x =>
      (g k m).elim (fun h => w.force h x) id⟩
  have b := fun k m => (g k m).elim CutSeam.admissibleSeam CutSeam.admissibleSeam
  obtain ⟨U, u, G⟩ := ((d.finiteSeamCover f s b).inter (j.finiteSeamCover f s b)).works B a y
  refine ⟨_, inter_mem u (inter_mem d.near j.near), ?_⟩
  intro Q r h
  obtain ⟨F, t, n, l⟩ := G r fun q => (h q).1
  rw [e] at l
  exact ⟨F, fine_by (fun q x m => (t q x m).1) n (fun q => (h q).2.1),
    fine_by (fun q x m => (t q x m).2) n (fun q => (h q).2.2), l⟩

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle

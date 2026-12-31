module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBuildPlacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrimAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalEndpoints
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicEnd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative

/-!
# Escape classification and exhaustion (V R2.1–R2.5)

From the path analysis, in the AF case:
* geodesics escaping in the occupied region of MG can
  reach the edge, go to the tip, or approach Scri;
* no timelike-geodesic first exit in MG, so this exhausts the future;
* timelike incompleteness, lightlike geodesic completeness only toward Scri,
  singular rays (finite affine length, unbounded curvature) only toward the tip;
* access and height control for the far-piece visibility argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology

namespace ST

/-- A nondegenerate future-directed geodesic on a nonempty interval;
also record a flag for when we require a timelike one. -/
structure Track (S : ST) (massive : Prop) (I : Set ℝ) (x : ℝ → S) (v : ℝ → X 4) : Prop where
  ord : I.OrdConnected
  ne : I.Nonempty
  geo : S.Geodesic x v I
  fut : ∀ t ∈ I, S.Future (x t) (v t)
  nz : ∀ t ∈ I, v t ≠ 0
  time : massive → ∀ t ∈ I, S.Timelike (x t) (v t)

variable {S T : ST} {massive : Prop} {I K : Set ℝ} {x : ℝ → S} {v : ℝ → X 4}

namespace Track

variable (h : S.Track massive I x v)
include h

theorem causal (s : S.Regular 40) : S.Causal x I :=
  .of_tangent s.rOne h.ord h.geo.tangent h.fut

theorem sub (sub : K ⊆ I) (ord : K.OrdConnected) (ne : K.Nonempty) :
    S.Track massive K x v :=
  ⟨ord, ne, h.geo.mono sub, fun _ m => h.fut _ (sub m),
    fun _ m => h.nz _ (sub m), fun f _ m => h.time f _ (sub m)⟩

theorem bounded (s : S.Regular 40) (e : S.Ends x (topOf I)) : BddAbove I := by
  obtain ⟨t, m⟩ := h.ne
  obtain ⟨p, hp, l⟩ := e
  exact (h.geo.extend_top s.rTwo h.ord m (h.nz _ m) hp l).1

theorem lift {i : T → S} {y : ℝ → T} (hi : T.IsoEmb S i)
    (s : S.Regular 40) (r : T.Regular 40)
    (m : MapsTo y I T.pts) (e : EqOn (i ∘ y) x I) :
    ∃ w, T.Track massive I y w ∧
      ∀ t ∈ I, (T.diff S.toAtlas i (y t)).mv (w t) = v t := by
  let w t := (T.diff S.toAtlas i (y t)).inv.mv (v t)
  have d t (ht : t ∈ I) : (T.diff S.toAtlas i (y t)).mv (w t) = v t :=
    Mat.mv_inv_mv ((hi.isoAt (m ht)).det r (m ht)) _
  refine ⟨w, ⟨h.ord, h.ne, hi.lift_geodesic r.rOne s.rOne m
    (h.geo.congr e.symm (fun _ _ => rfl)), ?_, ?_, ?_⟩, d⟩
  · intro t ht
    rw [← (hi.isoAt (m ht)).future_iff r s (m ht), d t ht, show i _ = _ from e ht]
    exact h.fut _ ht
  · intro t ht n
    apply h.nz _ ht
    rw [← d t ht, n, Mat.mv_zero]
  · intro f t ht
    rw [← (hi.isoAt (m ht)).timelike_iff r s (m ht), d t ht, show i _ = _ from e ht]
    exact h.time f _ ht

end Track

theorem Regular.track {p : S} {u} (s : S.Regular 40) (m : p ∈ S.pts) (hu : S.Timelike p u) :
    S.Track True (S.times p u) (S.shoot p u) (S.shootVel p u) :=
  ⟨ordConnected_times, ⟨0, zero_mem_times.mpr m⟩, s.rTwo.geodesic_shoot p u,
    fun _ ht => (s.rTwo.shoot_timelike ht hu).future,
    fun _ ht => (s.rTwo.shoot_timelike ht hu).ne,
    fun _ _ ht => s.rTwo.shoot_timelike ht hu⟩

theorem track_light (o : I.OrdConnected) (n : I.Nonempty)
    (g : S.Geodesic x v I) (l : ∀ t ∈ I, S.Lightlike (x t) (v t)) :
    S.Track False I x v :=
  ⟨o, n, g, fun t m => (l t m).future, fun t m => (l t m).ne, False.elim⟩

theorem Ends.curvature (e : S.Ends x (topOf I))
    (s : S.Regular 40) (m : MapsTo x I S.pts) :
    ∃ b, ∀ᶠ t in topOf I, |S.kretsch (x t)| ≤ b := by
  obtain ⟨p, hp, l⟩ := e
  obtain ⟨b, hb⟩ := exists_gt |S.kretsch p|
  exact ⟨b, ((s.rTwo.continuousOn_kretsch.abs _ hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨l, mem_of_superset self_mem_topOf m⟩)) (ge_mem_nhds hb)⟩

end ST

namespace Global

open Cyl (rad)

variable {S : ST} {base : Set S} {J : ℕ} {P : Pieces} {G : Joined P}

abbrev Joined.bay (G : Joined P) (i : G.world → S) : Bridge S :=
  ⟨G.world, G.foot, G.edge, i⟩

abbrev Joined.patch (G : Joined P) (i : G.world → S) : CollapsePatch S :=
  inlet (G.bay i) P.early G.early

/-- Complete setting for V R2, after the placement and tip analysis:
a `Corridor` mounted in a Cauchy development over the whole base. -/
structure Fleet (base : Set S) (J : ℕ) (G : Joined P) (i : G.world → S)
    (v₀ : CData (X 3)) (es : Emitters S) (c κlo κstar : ℝ) : Prop where
  m : Mounted base 0 J (G.bay i) P.early G.early
  k : Corridor P J G v₀
  foot : base ⊆ (G.bay i).region
  pos : 0 < c
  echoes : (G.patch i).Echoes base es c κlo κstar

namespace Fleet

variable {i : G.world → S} {v₀ : CData (X 3)} {es : Emitters S} {c κlo κstar : ℝ}
variable (h : Fleet base J G i v₀ es c κlo κstar)
variable {massive : Prop} {I : Set ℝ} {x : ℝ → S} {v : ℝ → X 4} {y : ℝ → G.world}

local notation "B" => G.bay i

include h

theorem portal : (B).Portal base 0 J := h.m.portal h.echoes h.pos

private theorem thick : G.world.ThickSub G.edgeᶜ :=
  Atlas.thickSub_of_relOpen h.m.panel.offEdge

private theorem inverse : ∃ g, HomeoOn (B).inside (B).region i g := by
  have : Nonempty G.world := ⟨h.m.nonempty.choose⟩
  have emb := h.m.isoEmb.emb.relEmbedding
  exact ⟨_, emb.homeoOn emb.inj.leftInvOn_invFunOn⟩

/-- Lift an ambient segment in the region to the joined world. -/
theorem lift (r : S.Track massive I x v) (m : MapsTo x I (B).region) :
    ∃ y w, G.world.Track massive I y w ∧ MapsTo y I (B).inside ∧ EqOn (i ∘ y) x I ∧
      ∀ t ∈ I, ((B).pre.diff S.toAtlas i (y t)).mv (w t) = v t := by
  obtain ⟨g, hg⟩ := h.inverse
  let y := g ∘ x
  have inside : MapsTo y I (B).inside := hg.inv_maps.comp m
  have eq : EqOn (i ∘ y) x I := fun _ a => hg.right (m a)
  obtain ⟨w, s, d⟩ := r.lift h.m.isoEmb h.m.regular h.m.preReg inside eq
  exact ⟨y, w, ⟨s.ord, s.ne, ((ST.geodesic_sub h.k.reg.rOne h.thick).mp s.geo).1,
    s.fut, s.nz, s.time⟩, inside, eq, d⟩

private theorem kretsch {p} (m : p ∈ (B).inside) :
    S.kretsch (i p) = G.world.kretsch p :=
  ((h.m.isoEmb.isoAt m).kretsch h.m.preReg.rTwo h.m.regular.rTwo m).symm.trans
    (h.k.reg.rTwo.kretsch_sub h.thick m)

theorem far : P.far.OK P.d := h.k.source.far

/-- More precise conclusion for the run eventually in the far piece. -/
theorem tail (r : G.world.Run y I (topOf I)) (a : ∀ᶠ t in topOf I, y t ∈ G.farPart) :
    ∃ K ⊆ I, topOf K = topOf I ∧ ∃ z, (P.far.world preBand).Run z K (topOf K) ∧
      EqOn (G.far ∘ z) y K ∧
      (∀ᶠ t in topOf K, z t ∈ P.far.incl) ∧
      ∃ p ∈ P.far.domain 0, p 0 = 0 ∧ Tendsto z (topOf K) (𝓝 p) := by
  obtain ⟨K, sub, r', e, m⟩ := r.shrink_top a
  obtain ⟨z, s, eq⟩ := r'.lift self_mem_topOf h.k.gate.right.toIsoEmb
    h.k.lock.nr h.k.reg.rOne (fun t => m t)
  obtain ⟨p, hp, u, l⟩ := h.far.future s
  have g : -P.far.gate < p 0 := u.symm ▸ neg_neg_of_pos h.far.gate_pos
  refine ⟨K, sub, e, z, s, eq, ?_, p, ⟨g.le, u.le, ?_⟩, u, l⟩
  · filter_upwards [self_mem_topOf,
      ((continuous_apply 0).continuousAt.tendsto.comp l) (lt_mem_nhds g)] with t ht b
    exact ⟨⟨b, (s.causal.maps ht).1.2⟩, (s.causal.maps ht).2⟩
  · rw [add_zero]; exact neg_le_neg hp

private theorem scri {z : ℝ → X 4} (r : (P.far.world preBand).Track massive I z v)
    {p : X 4} (hp : p 0 = 0) (l : Tendsto z (topOf I) (𝓝 p)) :
    (¬ massive) ∧ ¬ BddAbove I := by
  have d := h.k.lock.nice
  have m := (r.causal (h.far.regular d)).maps
  have g := (ST.geodesic_coord h.k.lock.nr
    (fun _ hx => by
      obtain ⟨a, b, c⟩ := h.far.metric (d.far_domain hx) hx.1.2
      exact ⟨a.of_le (by decide), b, c⟩) m).mp r.geo
  obtain ⟨b, k⟩ := h.far.arrive r.ne r.ord g
    (fun _ ht => ⟨d.far_domain (m ht), (m ht).1.2⟩) r.fut hp l
  obtain ⟨t, ht⟩ := r.ne
  exact ⟨fun f => (r.time f t ht).1.ne (k t ht).1, b⟩

/-- For future-directed lifted geodesic segments: regular endpoint in
the joined world (possibly at edge), escape to tip, or escape to Scri. -/
theorem escapes (r : G.world.Track massive I y v)
    (m : MapsTo y I (B).inside) (e : EqOn (i ∘ y) x I) :
    G.world.Ends y (topOf I) ∨ (G.patch i).ToTip x I ∨
      (¬ massive) ∧ (¬ BddAbove I) ∧
      ∃ p ∈ P.far.domain 0, p 0 = 0 ∧ ∃ z, Tendsto z (topOf I) (𝓝 p) ∧
        ∀ᶠ t in topOf I, z t ∈ P.far.strip 0 ∧ i (G.far (z t)) = x t := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  have run : G.world.Run y I (topOf I) := ⟨r.causal h.k.reg, r.ord, r.ne, no⟩
  rcases h.k.future run with tip | a
  · left
    intro b
    filter_upwards [self_mem_topOf, tip b] with t ht k
    obtain ⟨z, hz, bz, eq⟩ := k
    exact ⟨_, bz, located_core.mpr ⟨z, hz, (congrArg i eq).trans (e ht), rfl⟩⟩
  right
  obtain ⟨K, sub, f, z, s, q, w, p, hp, u, l⟩ := h.tail run a
  obtain ⟨_, d, -⟩ := (r.sub sub s.ord s.ne).lift h.k.gate.right.toIsoEmb
    h.k.reg (h.far.regular h.k.lock.nice) s.causal.maps q
  obtain ⟨massless, long⟩ := h.scri d u l
  rw [← f]
  refine ⟨massless, fun b => long (b.mono sub), p, hp, u, z, l, ?_⟩
  filter_upwards [self_mem_topOf, w] with t ht inc
  have eq : G.far (z t) = y t := q ht
  refine ⟨⟨inc.1, ?_⟩, (congrArg i eq).trans (e (sub ht))⟩
  rw [sub_zero]
  exact lt_of_le_of_ne inc.2 (fun n => (m (sub ht)).2
    (eq ▸ (h.k.far_edge _ (s.causal.maps ht)).mpr n.symm))

private theorem limit (m : MapsTo y I (B).inside) (e : EqOn (i ∘ y) x I)
    {p} (l : Tendsto y (topOf I) (𝓝 p)) (a : p ∈ (B).inside) :
    Tendsto x (topOf I) (𝓝 (i p)) :=
  ((h.m.map.cont _ a).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨l, mem_of_superset self_mem_topOf m⟩)).congr'
      (mem_of_superset self_mem_topOf e)

/-- Any ambient endpoint of a timelike segment in the region
is also in the region.

* Regular lifted endpoint: not on edge (away); so it places to q.
* Tip: escape contradicts even reaching the single q.
* Scri: impossible for timelike.
-/
theorem no_exit (r : S.Track True I x v) (m : MapsTo x I (B).region)
    {q} (a : q ∈ S.pts) (l : Tendsto x (topOf I) (𝓝 q)) :
    q ∈ (B).region := by
  have := topOf_neBot r.ne
  obtain ⟨y, w, s, b, e, -⟩ := h.lift r m
  rcases h.escapes s b e with regular | tip | n
  · obtain ⟨p, hp, g⟩ := regular
    by_cases f : p ∈ G.edge
    · obtain ⟨U, un, miss⟩ := h.portal.away p f q a
      have gg : Tendsto y (topOf I) (𝓝[(B).inside] p) :=
        tendsto_nhdsWithin_iff.mpr ⟨g, mem_of_superset self_mem_topOf b⟩
      obtain ⟨t, ⟨k, here⟩, ht⟩ :=
        (((gg.eventually miss).and (l.eventually un)).and self_mem_topOf).exists
      exact (k (show i (y t) ∈ U from (show i _ = _ from e ht).symm ▸ here)).elim
    exact ⟨p, ⟨hp, f⟩, tendsto_nhds_unique (h.limit b e g ⟨hp, f⟩) l⟩
  · obtain ⟨d, miss⟩ := eventually_atTop.mp
      (h.m.escape h.echoes h.pos _ (singleton_subset_iff.mpr a) isCompact_singleton)
    obtain ⟨t, ⟨u, hu, p⟩, ht⟩ := ((tip d).and self_mem_topOf).exists
    exact (miss u hu _ p _ rfl
      ((r.causal h.m.regular).le_top h.m.regular.rOne r.ord ht a l)).elim
  · exact (n.1 trivial).elim

/-- Now follow a timelike segment forward; any first exit
contradicts `no_exit`. -/
private theorem follow (r : S.Track True I x v)
    {a b} (ha : a ∈ I) (hb : b ∈ I) (ab : a ≤ b)
    (m : x a ∈ (B).region) : x b ∈ (B).region := by
  have c := r.causal h.m.regular
  have sub := r.ord.out ha hb
  have k : MapsTo x (Icc a b) (S.J base) := by
    obtain ⟨p, hp, l⟩ := h.m.above m
    exact fun _ t => ⟨p, hp, l.trans (c.le t.1 (r.ord.out ha (sub t)))⟩
  by_contra n
  obtain ⟨t, ht, bad, _, ok⟩ := ST.first_exit (c.cont.mono sub) k m
    (fun all => n (all ⟨ab, le_rfl⟩))
  have no := (h.m.relOpen.relClosed_diff.2 ⟨bad, k ht⟩).2
  have lt := ht.1.lt_of_ne (by rintro rfl; contradiction)
  refine no (h.no_exit (r.sub (Ico_subset_Icc_self.trans (r.ord.out ha (sub ht)))
    ordConnected_Ico (nonempty_Ico.mpr lt)) ok (c.maps (sub ht)) ?_)
  rw [topOf_Ico lt]
  exact (c.cont _ (sub ht)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsLT lt) (r.ord.out ha (sub ht))))

/-- For any point in the future, a maximal ambient timelike
geodesic through it meets the base. Now use `follow` (or prefix
if the path is the other way round). -/
theorem exhaust : (B).region = S.J base := by
  refine Subset.antisymm h.m.above ?_
  intro q m
  have p := ST.J_subset m
  have tv := (h.m.regular.oriented _ p).timelike_dual
  obtain ⟨t, ht, b⟩ := h.m.cauchy.shoot_hits h.m.regular.rTwo h.m.open_ p tv.future tv.ne
  rcases le_total t 0 with le | le
  · exact ST.shoot_zero p _ ▸
      h.follow (h.m.regular.track p tv) ht (ST.zero_mem_times.mpr p) le (h.foot b)
  · exact h.m.down m (h.m.regular.rTwo.le_shoot tv.future ht le) (h.foot b)

private theorem after {p q} (m : p ∈ (B).region) (l : S.Le p q) :
    q ∈ (B).region := by
  obtain ⟨a, b, v⟩ := h.m.above m
  exact h.exhaust.ge ⟨a, b, v.trans l⟩

/-! ## Ambient classifications -/

/-- Final tail above base. -/
private theorem onward (r : S.Track massive I x v)
    (no : ¬ S.Ends x (topOf I)) :
    ∃ K ⊆ I, topOf K = topOf I ∧ S.Track massive K x v ∧ MapsTo x K (B).region := by
  have c := r.causal h.m.regular
  obtain ⟨t, m, q⟩ := h.m.cauchy.forward h.m.regular.rOne h.m.open_ h.m.ambient_sc c r.ord r.ne no
  exact ⟨_, inter_subset_left, topOf_inter_Ici m,
    r.sub inter_subset_left (r.ord.inter ordConnected_Ici) ⟨t, m, mem_Ici.mpr le_rfl⟩,
    fun _ a => h.after (h.exhaust.ge q) (c.le a.2 (r.ord.out m a.1))⟩

/-- If running for infinite affine time then must go to Scri
(finite duration in both the regular and tip cases). -/
theorem light (r : S.Track massive I x v) (long : ¬ BddAbove I) :
    (¬ massive) ∧ ∃ p ∈ P.far.domain 0, p 0 = 0 ∧ ∃ z, Tendsto z atTop (𝓝 p) ∧
      ∀ᶠ t in atTop, z t ∈ P.far.strip 0 ∧ i (G.far (z t)) = x t := by
  obtain ⟨K, _, e, t, m⟩ := h.onward r (long ∘ r.bounded h.m.regular)
  obtain ⟨y, w, s, b, g, -⟩ := h.lift t m
  have f := e.trans (topOf_atTop r.ord long)
  have inf : ¬ BddAbove K := by
    have k : K ∈ atTop := f ▸ self_mem_topOf
    rintro ⟨a, b⟩
    obtain ⟨p, l, z⟩ := ((eventually_gt_atTop a).and k).exists
    exact l.not_ge (b z)
  rcases h.escapes s b g with reg | tip | sea
  · exact (inf (s.bounded h.k.reg reg)).elim
  · exact (inf (h.echoes.bounded t.ord t.geo t.fut t.nz tip)).elim
  · rw [← f]
    exact ⟨sea.1, sea.2.2⟩

theorem timelike {p u} (m : p ∈ S.pts) (tv : S.Timelike p u) : BddAbove (S.times p u) :=
  by_contra fun long => (h.light (h.m.regular.track m tv) long).1 trivial

/-- Singular rays can't reach Scri (finite affine time), can't
have regular end (blowup), so must go to tip. -/
theorem singular {a b} (k : S.SingularRay a b x v) :
    (G.patch i).ToTip x (Ioo a b) := by
  have r := ST.track_light ordConnected_Ioo (nonempty_Ioo.mpr k.order) k.geodesic k.lightlike
  obtain ⟨K, sub, e, t, m⟩ := h.onward r (by
    intro end_
    obtain ⟨d, bound⟩ := end_.curvature h.m.regular (r.causal h.m.regular).maps
    rw [topOf_Ioo k.order] at bound
    exact k.curvature d (bound.mono fun _ => not_lt_of_ge))
  obtain ⟨y, _, s, p, g, -⟩ := h.lift t m
  rcases h.escapes s p g with reg | tip | sea
  · obtain ⟨d, bound⟩ := reg.curvature h.k.reg (s.causal h.k.reg).maps
    exfalso
    apply k.curvature d
    rw [← e.trans (topOf_Ioo k.order)]
    filter_upwards [self_mem_topOf, bound] with u hu a
    rw [← show i _ = _ from g hu, h.kretsch (p hu)]
    exact not_lt_of_ge a
  · intro d
    change ∀ᶠ t in topOf (Ioo a b), _
    rw [← e]
    exact tip d
  · exact (sea.2.1 (bddAbove_Ioo.mono sub)).elim

/-- Timelike launch in the region. If it doesn't go to tip,
its lift extends to a regular arrival; this can only be on
the edge. For a launch from base this gives an actual flight
(`lands` below). -/
private theorem dive {p u} (m : p ∈ (B).region) (tv : S.Timelike p u) :
    (G.patch i).ToTip (S.shoot p u) (S.times p u) ∨
      ∃ t y w, 0 < t ∧ G.world.Geodesic y w (Icc 0 t) ∧ MapsTo y (Ico 0 t) (B).inside ∧
        y t ∈ G.edge ∧ i (y 0) = p ∧
        ((B).pre.diff S.toAtlas i (y 0)).mv (w 0) = u ∧ G.world.Lt (y 0) (y t) := by
  have q := ST.J_subset (h.m.above m)
  let D := S.times p u ∩ Ici 0
  have z : 0 ∈ D := ⟨ST.zero_mem_times.mpr q, mem_Ici.mpr le_rfl⟩
  have r := (h.m.regular.track q tv).sub inter_subset_left
    (ST.ordConnected_times.inter ordConnected_Ici) ⟨0, z⟩
  obtain ⟨x, v, s, b, e, d⟩ := h.lift r
    (fun _ a => h.after m (h.m.regular.rTwo.le_shoot tv.future a.1 a.2))
  have f : topOf D = topOf (S.times p u) := topOf_inter_Ici z.1
  rcases h.escapes s b e with reg | tip | n
  case inr.inl =>
    left
    intro g
    change ∀ᶠ t in topOf (S.times p u), _
    rw [← f]
    exact tip g
  case inr.inr => exact (n.1 trivial).elim
  right
  obtain ⟨a, ha, l⟩ := reg
  have edge : a ∈ G.edge := by
    by_contra no
    apply h.m.regular.rTwo.no_ends_shoot_top h.m.open_ q tv.ne
    rw [← f]
    exact ⟨i a, h.m.map.maps ⟨ha, no⟩, h.limit b e l ⟨ha, no⟩⟩
  -- Extend lifted segment through its final parameter.
  obtain ⟨bd, y, w, g, hx, hv, eq⟩ :=
    s.geo.extend_top h.k.reg.rTwo s.ord z (s.nz _ z) ha l
  let t := sSup D
  have pos : 0 < t := (le_csSup bd z).lt_of_ne fun h0 =>
    (b z).2 ((show x 0 = a from (hx z).trans ((congrArg y h0).trans eq)) ▸ edge)
  -- Everything before that parameter was in D.
  have sub : Ico 0 t ⊆ D := by
    intro k mk
    obtain ⟨n, hn, lt⟩ := exists_lt_of_lt_csSup s.ne mk.2
    exact s.ord.out z hn ⟨mk.1, lt.le⟩
  have geo : G.world.Geodesic y w (Icc 0 t) := by
    apply g.mono
    intro k mk
    exact mk.2.eq_or_lt.imp_right fun lt => sub ⟨mk.1, lt⟩
  refine ⟨t, y, w, pos, geo, ?_, ?_, ?_, ?_, ?_⟩
  · intro k mk
    rw [← hx (sub mk)]
    exact b (sub mk)
  · exact (show y t = a from eq) ▸ edge
  · rw [← hx z]
    exact (e z).trans (ST.shoot_zero q _)
  · rw [← hx z, ← hv z]
    exact (d _ z).trans (ST.shootVel_zero q _)
  · -- Timelike related to the endpoint
    obtain ⟨sub', e', -⟩ := geo.eq_shoot h.k.reg.rTwo ordConnected_Icc ⟨le_rfl, pos.le⟩ rfl rfl
    have ht : t ∈ Icc 0 t := ⟨pos.le, le_rfl⟩
    rw [e' ht]
    apply h.k.reg.rTwo.lt_shoot _ (sub' ht) pos
    rw [← hx z, ← hv z]
    exact s.time trivial 0 z

theorem lands {u : S.TanPt} (a : u ∈ S.launch base) :
    (B).Lands u (B).edge ∨ (G.patch i).ToTip (S.shoot u.base u.vec) (S.times u.base u.vec) := by
  rcases h.dive (h.foot a.2.1) a.2.2.1 with tip | ⟨t, y, w, pos, g, b, e, q, d, -⟩
  · exact .inr tip
  left
  exact ⟨t, y, w, ⟨pos, g, (h.m.initial _ (b ⟨le_rfl, pos⟩)).mp (by
    show i _ ∈ _
    rw [q]
    exact a.2.1), q, d, b, e⟩, e⟩

/-! ## Edge access

To reach the edge, dive from inside along a timelike geodesic.
If it goes to tip we divert to the edge from a late core slice,
using the second repeated peak test. Then proceed on to far
using an endless path along the edge. -/

private theorem via_tip {p} (m : p ∈ (B).inside)
    (t : ∀ a, ∃ u ≥ a, ∃ q, (G.patch i).Located q u ∧ S.Le (i p) q) :
    ∃ q ∈ G.edge, G.world.Lt p q := by
  -- Rewind to locate the start.
  obtain ⟨_, _, _, z, l⟩ := t 0
  obtain ⟨a, _, here⟩ := h.m.rewind (h.m.above ⟨p, m, rfl⟩) l z
  -- Choose a slice as in the peak test after the start.
  obtain ⟨_, _, peak⟩ := h.echoes.peak
  obtain ⟨_, _, ge, _, _, _, _, s, r, k⟩ := (peak a).exists
  -- Travel to a later core point, crossing this slice.
  obtain ⟨_, b, _, u, g⟩ := t s
  obtain ⟨_, ⟨st, y, hy, rfl⟩, le, _⟩ := h.m.between g here u ⟨ge.trans r.1, b⟩
  -- Divert to edge at the slice.
  obtain ⟨_, _, x, hx, lt⟩ := k y hy
  have v := h.m.of_lt lt
  have step := (h.m.le_iff h.m.regular m (h.m.in_core (EarlySlab.mem_core.mpr ⟨st, hy⟩))).mp le
  exact ⟨_, (h.m.rampart.edge_test _ lt.right).mpr hx,
    step.trans_lt h.k.reg.rOne h.m.gated v⟩

private theorem reach {p} (m : p ∈ (B).inside) :
    ∃ q ∈ G.edge, G.world.Lt p q := by
  have pt : i p ∈ S.pts := h.m.map.maps m
  have tv := (h.m.regular.oriented _ pt).timelike_dual
  rcases h.dive ⟨p, m, rfl⟩ tv with tip | ⟨_, _, _, pos, _, b, e, u, _, lt⟩
  · refine h.via_tip m fun a => ?_
    obtain ⟨t, k, d⟩ := (eventually_topOf (h.m.regular.track pt tv).ne).mp (tip a)
    have ht := max_rec' (· ∈ S.times _ _) k (ST.zero_mem_times.mpr pt)
    obtain ⟨s, l, z⟩ := d (max t 0) ht (le_max_left ..)
    exact ⟨s, l, _, z, h.m.regular.rTwo.le_shoot tv.future ht (le_max_right ..)⟩
  · rw [h.m.isoEmb.emb.inj (b ⟨le_rfl, pos⟩) m u] at lt
    exact ⟨_, e, lt⟩

omit h in
private theorem double_rev (W : ST) (z : ℝ → W) :
    W.rev.rev.Causal z I → W.Causal z I := by
  change (ST.mk _ _ (- -W.τ)).Causal z I → _
  rw [neg_neg]
  exact id

private theorem onward_edge {p} (m : p ∈ G.edge) :
    ∃ z, G.world.Run z (Ici 0) (topOf (Ici 0)) ∧ z 0 = p := by
  have r := h.k.reg.rOne
  obtain ⟨x, c, _, e, no⟩ := ST.exists_endless_of_pred r.rev (h.k.panel.lc h.k.reg) h.k.sc
    h.m.edge_closed (fun _ a => by
      obtain ⟨_, n, _, l⟩ := h.m.edge_succ a self_mem_nhdsWithin
      exact ⟨_, n, (h.m.edge_path a l).rev r⟩) m
  have z := c.comp_rev r.rev (I' := Ici 0) continuous_neg.continuousOn
    (fun _ t => mem_Iic.mpr (neg_nonpos.mpr t)) (fun _ _ _ _ => neg_le_neg)
  rw [topOf_Ici]
  refine ⟨_, ⟨double_rev _ _ z, ordConnected_Ici, nonempty_Ici, ?_⟩, by simpa using e⟩
  rintro ⟨q, hq, l⟩
  exact no ⟨q, hq, (l.comp tendsto_neg_atBot_atTop).congr fun t => congrArg x (neg_neg t)⟩

theorem access {p} (m : p ∈ (B).inside) :
    ∃ z ∈ P.far.incl, rad z = 1 ∧ G.world.Lt p (G.far z) := by
  obtain ⟨q, b, l⟩ := h.reach m
  obtain ⟨y, r, rfl⟩ := h.onward_edge b
  have le t (ht : t ∈ Ici 0) := r.causal.le (mem_Ici.mp ht) Icc_subset_Ici_self
  rcases h.k.future r with tip | sea
  · have := topOf_neBot r.ne
    obtain ⟨t, ⟨_, a, _, e⟩, ht⟩ := ((tip 0).and self_mem_topOf).exists
    exact ((h.m.in_core a).2 (e.symm ▸ h.m.edge_future (le _ ht) b)).elim
  obtain ⟨_, sub, _, w, s, g, k, -⟩ := h.tail r sea
  have := topOf_neBot s.ne
  obtain ⟨t, n, u⟩ := (k.and self_mem_topOf).exists
  have step := le t (sub u)
  rw [← show G.far _ = _ from g u] at step
  exact ⟨_, n, (h.k.far_edge _ (s.causal.maps u)).mp (h.m.edge_future step b),
    l.trans_le h.k.reg.rOne h.m.gated step⟩

/-! ## Far geometry and height bound -/

theorem far_open : RelOpen G.world.pts (G.far '' P.far.incl) := by
  apply open_off h.k.gate.right (h.k.early.relClosed.union h.k.gate.left.relClosed)
  · rw [← h.k.cover, ← union_assoc, union_comm]
    exact Subset.rfl
  · refine ⟨fun _ a => ⟨⟨a.1.1.le, a.1.2⟩, a.2⟩, fun x a => ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_apply 0).continuousAt (lt_mem_nhds a.1.1))] with _ b k
    exact ⟨⟨k, b.1.2⟩, b.2⟩
  · intro x a
    have b : x ∈ P.far.region preBand := ⟨⟨a.1.1.le, a.1.2⟩, a.2⟩
    exact not_or.mpr ⟨Set.disjoint_left.mp h.k.disjoint.symm ⟨x, b, rfl⟩,
      h.k.gate.far_off b a.1.1⟩

private theorem dry {x : X 4} (a : x ∈ P.far.region preBand) (d : 1 < rad x) :
    G.far x ∈ (B).inside :=
  ⟨h.k.gate.right.reg.maps a, fun e => d.ne' ((h.k.far_edge _ a).mp e)⟩

/-- To bound ret in the future of any compact, it's enough
to start with a compact above base: use compactness of truncated
future to move start points from below up to base. -/
private theorem starts {K} (d : K ⊆ S.pts) (k : IsCompact K) :
    ∃ U ⊆ (B).region, IsCompact U ∧
      ∀ p ∈ K, ∀ q ∈ (B).region, S.Le p q → ∃ z ∈ U, S.Le z q := by
  rw [h.exhaust]
  have r := h.m.regular.rOne
  have o := h.m.open_
  have s := h.m.ambient_sc
  have b := h.m.cauchy
  let V := K ∪ S.J K ∩ S.rev.J base
  have v : V ⊆ S.pts := union_subset d (inter_subset_left.trans ST.J_subset)
  refine ⟨V ∩ S.J base, inter_subset_right, ?_, ?_⟩
  · have cl := b.relClosed_J r o s
    exact (cl.restrict v).isCompact (k.union (b.compact_trunc_future r o s d k))
  · intro p m q n l
    rcases (b.union r o s).ge (d m) with hi | lo
    · exact ⟨p, ⟨.inl m, hi⟩, l⟩
    obtain ⟨z, u, w, e⟩ := b.cross r o s l lo n
    exact ⟨z, ⟨.inr ⟨⟨p, m, w⟩, ST.subset_J (S := S.rev) b.sub u⟩, ST.subset_J b.sub u⟩, e⟩

theorem height {K} (d : K ⊆ S.pts) (k : IsCompact K) :
    ∃ a, ∀ p ∈ K, ∀ x ∈ P.far.region preBand, 1 < rad x → S.Le p (i (G.far x)) → a ≤ ret x := by
  obtain ⟨U, sub, u, f⟩ := h.starts d k
  obtain ⟨g, hg⟩ := h.inverse
  obtain ⟨a, b⟩ := h.k.height (u.image_of_continuousOn (hg.inv_cont.mono sub))
    (image_subset_iff.mpr fun _ hz => (hg.inv_maps (sub hz)).1)
  refine ⟨a, ?_⟩
  intro p n x hx r l
  have q := h.dry hx r
  obtain ⟨z, hz, w⟩ := f p n _ ⟨_, q, rfl⟩ l
  rw [← hg.right (sub hz)] at w
  exact b _ ⟨z, hz, rfl⟩ x hx ((h.m.le_iff h.m.regular (hg.inv_maps (sub hz)) q).mp w)

theorem sea (hJ : 100 ≤ J) : (B).Sea base (G.patch i) J es.Event P.far P.d G.far where
  toPortal := h.portal
  toReaches := h.m.reaches h.echoes h.pos
  exhaust := h.exhaust
  far := h.far
  level_far := h.k.source.far_level h.k.mf hJ
  closedPiece := h.k.gate.right
  open_far := h.far_open
  edge_far := h.k.far_edge
  offFoot _ hx := Set.disjoint_left.mp h.k.far_foot ⟨_, hx, rfl⟩
  future _ _ hx := h.k.onward hx
  height _ := h.height
  located _ _ e := h.echoes.good.located e
  compact := h.m.starts_compact
  escape := h.m.escape h.echoes h.pos
  not_far x hx r _ l := by
    obtain ⟨y, m, e, -⟩ := located_core.mp l
    have eq := h.m.isoEmb.emb.inj (h.m.in_core m) (h.dry hx r) e
    exact Set.disjoint_left.mp h.k.disjoint
      ⟨y, P.early.strip_sub_trim (core_strip h.m.early m), eq⟩ ⟨x, hx, rfl⟩
  access _ := h.access
  lands _ := h.lands
  light ord ub g l := (h.light (ST.track_light ord (nonempty_of_not_bddAbove ub) g l) ub).2

end Fleet
end Global

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

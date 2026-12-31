module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Stability.Emblem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Stable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Securing a lower scene

ADj2, ADl. Securing the open set of successes at a nominal solution,
including retention with high finite-order accuracy through the edge
as required in insertion.

* `open_view`: collect the parts supporting the experiments (waveform
  tests, center slice and rays) in a single threaded patch in the greatest
  development, through a drained compact between the start and these parts.
* `viewpoints`: for these patches, observations resistant to smooth
  perturbation hold on a neighborhood of data.
* `Tremor.hosted`: such a perturbed solution patch can always be copied
  into the greatest development of the perturbed datum, at least through
  the required parts. We use stability of drainage to get a consumable piece.
* `Tremor.win` and `Tremor.gleams`: readings and rays persist under these
  perturbations; the copied center slice sits to the future and we retain
  a close port there.

Here the perturbations are of a standard smooth solution. Thus we use a
fresh sequence argument (again via ultrafilter for convenience).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Stability

set_option autoImplicit false

noncomputable section

section

open Set Filter ADS.Tangent Ray Sweep
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ## Pane with everything we need to retain -/

def inset (K : Set (V 4)) : Set (V 4) :=
  {p ∈ K | 0 < p 0 ∧ K ∈ 𝓝[tube] p}

structure View {E : Experiment} (ts : List E.Test) (R : Scale) (o : Offset) (c : ℝ)
    (X : Universe) (μ : V 3 → X.M)
    (W : Wall (flat 4)) (K : Set (V 4)) (v : V 3 → V 4) : Prop where
  patch : ∃ U, W.Pane ∞ U ∧ K ⊆ U
  drained : Drained .unit W.h K
  bottom : sheet ⊆ K
  pos : ∀ p ∈ K, 0 ≤ p 0
  init : W.Span (tx 0)
  edge : ∀ θ, W.edgeMap θ = (0, θ)
  start : W.data (tx 0) = X.data
  copy : ∃ f, W.Copy X.W ∞ K f ∧ MapsTo f K X.U
  span : W.Span v
  data : W.data v = X.W.data μ
  rim : W.rim v = X.W.rim μ
  maps : MapsTo v disk (inset K)
  cover : ∀ a ∈ ts, ∀ q ∈ a.K, stamp R.m a.w.pol (o a.w.pol) q ∈ W.dom K
  light : ∃ L, IsCompact L ∧ L ⊆ inset K ∧
    Lit W.reverse L v World.disk (strip cylRev (o .past) R.m (c-1))

lemma unit_tube : Drum.unit.tube = tube := Set.ext fun _ => mem_disk.symm

lemma drain_down {W : Wall (flat 4)} {U : Set (V 4)}
    (h : W.Pane ∞ U) (K : Set (V 4)) {p} (hp : p ∈ U) :
    Down .unit W.h K p ↔ W.Down K p := by
  have ht : ∀ᶠ q in 𝓝 p, q ∈ tube ↔ 0 ≤ W.Ω q := by
    filter_upwards [eventually_nhdsWithin_iff.mp (h.tube.mem p hp), h.eventually hp]
      with q hq he
    exact (Iff.intro hq (fun hx => h.tube.subset hx)).trans he
  have he : tube =ᶠ[𝓝 p] {q | 0 ≤ W.Ω q} := ht.mono fun _ h => propext h
  unfold Down Wall.Down
  rw [unit_tube, nhdsWithin_eq_iff_eventuallyEqSet.mpr he]

variable {E : Experiment} {ts : List E.Test} {R : Scale} {O o : Offset}
  {k : ℕ} {c : ℝ} {X : Universe} {μ : V 3 → X.M} {r : ℝ}

lemma face_future [Wall.CausalAPI] (h : X.MG) {x} (hx : x ∈ X.face)
    (ht : 0 < (X.mark x).1) : x ∈ X.h.chronFuture X.U X.initial := by
  apply (h.whole.stamp hx).chronFuture.mpr
  rw [Wall.cut, h.slice.rim]
  exact ht

lemma stamp_points [Wall.CausalAPI] (h : LowerScene E ts R O o k c X μ r) :
    ∃ T, IsCompact T ∧ T ⊆ X.h.chronFuture X.U X.initial ∧
      ∀ a ∈ ts, ∀ q ∈ a.K, stamp R.m a.w.pol (o a.w.pol) q ∈ X.W.dom T := by
  let marks (a : E.Test) := stamp R.m a.w.pol (o a.w.pol) '' a.K
  let L := ⋃ a ∈ ts, marks a
  have hl : IsCompact L := ts.finite_toSet.isCompact_biUnion fun a _ =>
    a.compact.image (continuous_stamp (h.fits.smooth _).continuous)
  have sub : L ⊆ wallTimes X := by
    refine iUnion_subset fun a => iUnion_subset fun ha => ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (h.passes a ha q hq).1
  let : Nonempty X.M := ⟨μ 0⟩
  have hp := h.mg.isParam
  refine ⟨X.W.param X.U '' L, hl.image_of_continuousOn
    (hp.cd.continuousOn.mono (sub.trans inter_subset_left)), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hm, ht⟩ := sub hq
    apply face_future h.mg (hp.maps hm)
    change 0 < (X.W.mark _).1
    rwa [hp.mark _ hm]
  · intro a ha q hq
    have hl : stamp R.m a.w.pol (o a.w.pol) q ∈ L :=
      mem_iUnion₂.mpr ⟨a, ha, _, hq, rfl⟩
    exact ⟨_, ⟨mem_image_of_mem _ hl, (hp.maps (sub hl).1).2⟩, hp.mark _ (sub hl).1⟩

lemma open_view [Wall.CausalAPI] [Wall.FlowAPI] [PaneAPI] [Ray.API] [SurfaceAPI]
    (h : LowerScene E ts R O o k c X μ r) :
    ∃ W K v, View ts R o c X μ W K v := by
  obtain ⟨T, ct, st, marks⟩ := stamp_points h
  obtain ⟨L, cl, sl, lit⟩ := h.lit
  obtain ⟨W, U, K, f, weave, bottom, compact, down, emb, floor, cover⟩ :=
    h.mg.whole.stadium (ct.union (h.span.isCompact_image.union cl))
      (union_subset st (union_subset h.maps.image_subset sl))
  obtain ⟨_, sub, _, pane⟩ := weave.good.pane_near weave.sub weave.relOpen
    (fun p hp => weave.temporal p (weave.sub hp)) (fun p hp => weave.time p (weave.sub hp))
  have pos : ∀ p ∈ K, 0 ≤ (p : V 4) 0 := fun p hp => (weave.column p hp).1
  have drain : Drained .unit W.h K :=
    ⟨compact, unit_tube.symm ▸ sub.trans pane.tube.subset,
      fun p hp ht => (drain_down pane K (sub hp)).mpr (down p hp ht),
      fun p hp ht => (ht.not_ge (pos p hp)).elim⟩
  have cp := emb.asCopy weave.good.toLocal h.mg.toLocal weave.sub
  obtain ⟨e, rfl, se, _, _, back⟩ := cp.exists_oph
  have reaches (x) (hx : x ∈ T ∪ (μ '' disk ∪ L)) :
      x ∈ e '' K ∧ e.symm x ∈ inset K := by
    obtain ⟨p, hp, ht, hm, rfl⟩ := cover x hx
    exact ⟨mem_image_of_mem _ hp, by rw [e.left_inv (se hp)]; exact ⟨hp, ht, hm⟩⟩
  -- The initial disk in the pane.
  have start := h.mg.whole.span
  have cb := back.mono (show X.σ '' disk ⊆ e '' K by
    rw [← floor.image_eq, image_comp]
    exact image_mono bottom)
  have eq : EqOn (tx 0) (e.symm ∘ X.σ) disk := by
    intro z hz
    rw [Function.comp_apply, ← floor hz, Function.comp_apply,
      e.left_inv (se (bottom (mem_image_of_mem _ hz)))]
  have cd : CdNear (flat 3) (flat 4) ∞ (tx 0) disk :=
    ⟨_, isOpen_univ, subset_univ _, (cd_tx 0).cdOn⟩
  have init := (start.copy cb).congr cd eq
  -- The center disk.
  have cm := back.mono (show μ '' disk ⊆ e '' K from
    fun _ hx => (reaches _ (Or.inr (Or.inl hx))).1)
  refine ⟨W, K, e.symm ∘ μ, ⟨_, pane, sub⟩, drain, bottom, pos, init, ?_,
    (Wall.data_congr eq).trans (start.copy_data cb),
    ⟨_, cp, (emb.maps weave.good.toBasic).mono_left weave.sub⟩,
    h.span.copy cm, h.span.copy_data cm, h.span.toFace.copy_rim cm,
    fun z hz => (reaches _ (Or.inr (Or.inl (mem_image_of_mem μ hz)))).2, ?_, ?_⟩
  · intro θ
    change W.rim (tx 0) θ = _
    rw [Wall.rim_congr eq, start.toFace.copy_rim cb]
    exact h.mg.slice.rim θ
  · intro a ha q hq
    rw [← cp.dom_image]
    exact Wall.dom_mono (show T ⊆ e '' K from fun _ hx => (reaches _ (Or.inl hx)).1)
      (marks a ha q hq)
  · have cL := back.mono (show L ⊆ e '' K from fun _ hx => (reaches _ (Or.inr (Or.inr hx))).1)
    have mapped : MapsTo e.symm L (inset K) :=
      fun _ hx => (reaches _ (Or.inr (Or.inr hx))).2
    exact ⟨_, cl.image_of_continuousOn cL.cdNear.continuousOn, mapped.image_subset,
      lit.copy cL.reverse (mapsTo_image ..)⟩

/-! ## Perturbing the pane from germ data -/

open Ultra

variable {W : Wall (flat 4)} {K : Set (V 4)} {v : V 3 → V 4}

section
open SmoothBranching.Extensions
variable {a b : Rep} {m n : ℕ}

lemma germ_cd (h : a.Germ) {p} (hp : p ∈ sheet) : ContDiffAt ℝ n a p := by
  obtain ⟨_, sub, w⟩ := h.solution
  obtain ⟨_, s, g⟩ := w.regularNear
  have cd := (Lor.regular_flat.mp g).2.2.contDiffAt (g.isOpen.mem_nhds (s (sub hp)))
  exact cd.of_le (WithTop.coe_le_coe.mpr le_top)

lemma le_size (hb : b.Germ) (ha : a.Germ) {p} (hp : p ∈ sheet) :
    jnorm n (b - a) p ≤ Rep.size (b - a) n := by
  have ct : ContinuousOn (jnorm n (b - a)) sheet := fun _ hx =>
    ((germ_cd hb hx).sub (germ_cd ha hx)).continuousAt_jnorm.continuousWithinAt
  apply le_ciSup₂ _ p hp
  refine (isCompact_sheet.image_of_continuousOn ct).bddAbove.mono ?_
  exact iUnion_subset fun x => range_subset_iff.mpr fun hx => mem_image_of_mem _ hx

lemma size_mono (hb : b.Germ) (ha : a.Germ) (h : m ≤ n) :
    Rep.size (b - a) m ≤ Rep.size (b - a) n := by
  obtain ⟨_, hp⟩ := sheet_nonempty
  exact ciSup_le fun p => Real.iSup_le
    (fun hp => (jnorm_mono h).trans (le_size hb ha hp))
    ((jnorm_nonneg ..).trans (le_size hb ha hp))

lemma size_zero : Rep.size 0 n ≤ 0 :=
  ciSup_le fun _ => Real.iSup_le (fun _ => jnorm_le_iff.mpr fun _ _ => by simp) le_rfl

end

/-- Retaining any successful observations under smooth perturbation. -/
lemma viewpoints [InitialAPI] [CompatibleAPI] [PaneAPI] [Gloss]
    (view : View ts R o c X μ W K v) {A : Set IData} (hA : IData.Open A) (pt : X.data ∈ A)
    (success : IData → Prop) (n : ℕ)
    (works : ∀ W' D, Tremor n W W' D K → Ev (success (W'.data (tx 0)))) :
    ∃ B, IData.Open B ∧ X.data ∈ B ∧ B ⊆ A ∧ ∀ d ∈ B, success d := by
  obtain ⟨a, ha, hx⟩ := (hA.admissible _ pt).exists_germ
  -- Pass to counterexamples in the germ model at the precision for Gloss.
  suffices ∃ ε : ℝ, 0 < ε ∧
      ∀ b : Rep, b.Germ → Rep.size (b - a) (glossPrice n) < ε → success b.data by
    obtain ⟨ε, he, h⟩ := this
    obtain ⟨m, δ, hd, h'⟩ := hA.jet a ha (hx.symm ▸ pt)
    refine ⟨_, IData.open_ball ha (max m (glossPrice n)) (min ε δ), ⟨a, ha, hx, ?_⟩, ?_, ?_⟩
    · rw [sub_self]
      exact lt_of_le_of_lt size_zero (lt_min he hd)
    · rintro _ ⟨b, hb, rfl, hn⟩
      exact h' b hb (lt_of_le_of_lt (size_mono hb ha (le_max_left ..)) (lt_min_iff.mp hn).2)
    · rintro _ ⟨b, hb, rfl, hn⟩
      exact h b hb (lt_of_le_of_lt (size_mono hb ha (le_max_right ..)) (lt_min_iff.mp hn).1)
  by_contra! bad
  choose b hb near counter using (fun i : UIdx => bad _ (tol_pos (@UIdx.index i)))
  have hc : BootChange (glossPrice n) a.wall (fun {i} => (b i).wall) := by
    refine ⟨ha.pane, Eventually.of_forall (fun i => (hb i).pane),
      Eventually.of_forall (fun _ => rfl), fun ε hε => ?_⟩
    obtain ⟨l, hl⟩ := exists_tol_lt hε
    filter_upwards [ev_index l] with i hi p hp
    refine ⟨lt_of_le_of_lt (le_size (hb i) ha hp)
      ((near i).trans (lt_of_le_of_lt (tol_strictAnti.antitone hi) hl)), ?_⟩
    change jnorm _ (defZ - defZ) p < ε
    rw [sub_self]
    exact lt_of_le_of_lt (jnorm_le_iff.mpr fun _ _ => by simp) hε
  obtain ⟨_, pane, sub⟩ := view.patch
  have edge : a.wall.edgeMap = W.edgeMap :=
    funext fun θ => (a.mark_cylMap (0, θ)).trans (view.edge θ).symm
  obtain ⟨D, _, W', sd, dm, s, reg, ev, tends⟩ := Gloss.perturb pane sub view.drained
    view.bottom hc edge (hx.trans view.start.symm)
  obtain ⟨_, pane', -⟩ := ev.exists
  have trem : Tremor n W W' D K :=
    ⟨pane.restrict dm pane'.tube, sd,
      ev.mono (fun h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩),
      ⟨_, s, reg, ev.mono fun h => h.2.2.2.2⟩, tends⟩
  obtain ⟨i, hi, -, dat, -⟩ := ((works _ _ trem).and ev).exists
  rw [dat] at hi
  exact counter i hi

/-! ## Drained region for the perturbed pane -/

variable {n : ℕ} {W' : Hy (Wall (flat 4))} {D : Set (V 4)}

lemma pane_plumb [PaneAPI] (hw : W.Pane ∞ D) (hs : K ⊆ D) : Plumb .unit W.h K := by
  intro p hp
  rw [unit_tube]
  obtain ⟨_, sub, reg⟩ := hw.regularNear
  filter_upwards [hw.tube.mem _ (hs hp)] with q hq
  have cd := (Lor.regular_flat.mp reg).2.2.contDiffAt (reg.isOpen.mem_nhds (sub hq))
  exact ⟨⟨hw.sliced hq, by rw [← hw.cone_eq hq]; exact hw.time _ hq⟩, hw.cone_eq hq,
    cd.continuousAt.continuousWithinAt⟩

lemma Tremor.tracks [PaneAPI] (h : Tremor n W W' D K) (hn : 1 ≤ n) :
    Tracks .unit W.h K W'.h.mat := by
  obtain ⟨_, s, g, ev⟩ := h.halo
  constructor
  · intro p hp
    obtain ⟨q, hq, near⟩ := hp.near
    have le : ((1 : ℕ) : ℕ∞ω) ≤ n := Nat.cast_le.mpr hn
    constructor
    · filter_upwards [ev, near.mem (g.isOpen.mem_nhds (s hq))] with i hi hx
      exact ((Lor.regular_flat.mp hi).2.2.contDiffAt (g.isOpen.mem_nhds hx)).of_le le
    · have t := near.index_pair.map ((h.metric q hq).tendsto_jnorm le)
      obtain ⟨C, _, ht⟩ := t.bounded
      exact Budget.base.of_bound (bound_one_iff.mpr ⟨C, ht.mono fun h => h.le⟩)
  · intro p hp
    obtain ⟨q, hq, near⟩ := hp.near
    filter_upwards [ev, near.mem (g.isOpen.mem_nhds (s hq))] with i hi hx
    exact (hi.good _ hx).isSymm
  · intro p hp
    have hd := h.sub hp
    have t := (Near.const p).index_pair.map (h.metric p hp).tendsto
    refine ⟨_, t, ⟨h.pane.sliced hd, ?_⟩, ?_⟩
    · rw [← h.pane.cone_eq hd]; exact h.pane.time p hd
    · rw [← h.pane.cone_eq hd]; exact fun _ h => h

lemma Tremor.land [PaneAPI] [Propagation]
    (h : Tremor n W W' D K) (hn : 1 ≤ n) (view : View ts R o c X μ W K v) :
    ∃ L, K ⊆ L ∧ L ⊆ D ∧ (∀ p ∈ L, 0 ≤ p 0) ∧ Ev (Drained .unit W'.h L) := by
  have hu : ∀ p ∈ K, D ∈ 𝓝[Drum.unit.tube] p := by
    rw [unit_tube]
    exact fun p hp => h.pane.tube.mem p (h.sub hp)
  obtain ⟨L, sub, ev, hl⟩ := view.drained.grow (pane_plumb h.pane h.sub) (h.tracks hn) hu
  refine ⟨L ∩ {p | 0 ≤ p 0}, ?_, inter_subset_left.trans sub, fun _ hp => hp.2, ?_⟩
  · intro p hp
    exact ⟨mem_of_mem_nhdsWithin (view.drained.sub hp) (hl p hp), view.pos p hp⟩
  · filter_upwards [ev, h.like] with i hi hw
    refine (hi.change ?_).future
    intro p hp
    rw [unit_tube]
    filter_upwards [hw.pane.tube.mem _ (sub hp)] with q hq v hv
    change (Cone.ofSlice _).causal v
    rw [← hw.pane.cone_eq hq]
    exact hv

/-! ## Hosting the perturbed patch

The drained piece contains all the compact required by the lower view.
Consequently we get it in every realizing universe.
-/

structure Hosted (W : Wall (flat 4)) (K : Set (V 4)) (d : IData) : Prop where
  exists_universe : ∃ Y : Universe, Y.MG ∧ Y.data = d
  hosts (Y : Universe) : Y.MG → Y.data = d →
    ∃ f, W.Copy Y.W ∞ K f ∧ MapsTo f K Y.U ∧ EqOn (f ∘ tx 0) Y.σ disk

lemma hosted [PaneAPI] [Wall.FullAPI] [Piece.ConsumeAPI]
    (pane : W.Pane ∞ D) (span : W.Span (tx 0)) (edge : ∀ θ, W.edgeMap θ = (0, θ))
    {L : Set (V 4)} (sub : K ⊆ L) (sd : L ⊆ D) (bottom : sheet ⊆ K)
    (drain : Drained .unit W.h L) (pos : ∀ p ∈ L, 0 ≤ p 0) :
    Hosted W K (W.data (tx 0)) := by
  have rim : W.rim (tx 0) = fun θ => (0, θ) := funext edge
  constructor
  · obtain ⟨_, _, _, _, _, full, whole, data, eq⟩ := span.exists_full
    exact ⟨⟨_, _, _, _⟩, full.mg (whole.span.slice whole.maps (congrFun (eq.trans rim))), data⟩
  · intro Y mg data
    let P : Piece := ⟨flat 4, W, L, sheet⟩
    have zero (p) (hp : p ∈ L) (hz : p 0 = 0) : p ∈ sheet :=
      ⟨sp p, mem_tube.mp (pane.tube.subset (sd hp)), by rw [← hz, tx_sp]⟩
    have temp : W.h.TemporalOn (fun p : V 4 => p 0) L :=
      fun p hp => pane.temporal p (sd hp)
    have ok : P.Ok ∞ :=
      ⟨by decide, pane.toLocal.around.mono sd, drain.compact, ⟨_, temp⟩, bottom.trans sub,
        isCompact_sheet, fun p hp => (drain_down pane L (sd hp.1)).mp
          (drain.pos p hp.1 ((pos p hp.1).lt_of_ne' (fun h => hp.2 (zero p hp.1 h))))⟩
    have foot : P.Foot ∞ disk (tx 0) :=
      ⟨span.toSection, rfl, fun x hx =>
        ⟨_, ⟨temp _ (sub (bottom (mem_image_of_mem _ hx))), Eventually.of_forall (tx_zero _)⟩,
          Eventually.of_forall (fun p hp => ⟨pos p hp, zero p hp⟩)⟩⟩
    obtain ⟨_, cp, mp, eq⟩ := mg.full.consume mg.whole ok foot span.toFace data.symm
      (rim.trans (funext mg.slice.rim).symm)
    exact ⟨_, cp.mono sub, mp.mono_left sub, eq⟩

lemma Tremor.hosted [PaneAPI] [Propagation] [SurfaceAPI] [Wall.FullAPI] [Piece.ConsumeAPI]
    (h : Tremor n W W' D K) (hn : 1 ≤ n) (view : View ts R o c X μ W K v) :
    Ev (Hosted W' K (W'.data (tx 0))) := by
  obtain ⟨_, sub, sd, pos, land⟩ := h.land hn view
  have maps : MapsTo (tx 0) disk K := mapsTo_iff_image_subset.mpr view.bottom
  filter_upwards [land, h.span view.init maps, h.like] with i drain span like
  refine Stability.hosted like.pane span ?_ sub sd view.bottom drain pos
  intro θ
  unfold Wall.edgeMap
  rw [like.mark]
  exact view.edge θ

/-! ## Transferring the readings -/

def window (o : Offset) (R : Scale) (c : ℝ) : Set cyl :=
  stamp R.m .past (o .past) '' {q | |q.1| ≤ c}

def Win {E : Experiment} (ts : List E.Test) (R : Scale) (O o : Offset) (k : ℕ)
    (c : ℝ) (f : Shoe) (j : ℕ) (ε : ℝ) (d : IData) : Prop :=
  (∃ Y : Universe, Y.MG ∧ Y.data = d) ∧
  ∀ Y : Universe, Y.MG → Y.data = d →
    E.Hit R O Y o k ts ∧
    ∃ (g : Shoe) (ν : V 3 → Y.M), g.Valid ∧ f.Close g j ε ∧ g.Lower Y ν ∧
      Incoming Y ν (window o R c)

def Gleams (W : Wall (flat 4)) (K : Set (V 4)) (v : V 3 → V 4) (o : Offset)
    (R : Scale) (c : ℝ) : Prop :=
  ∀ (Y : Universe) (e : V 4 → Y.M), Y.MG → W.Copy Y.W ∞ K e → MapsTo e K Y.U →
    Incoming Y (e ∘ v) (window o R c)

lemma View.inside (view : View ts R o c X μ W K v) : MapsTo v disk K :=
  fun _ hx => (view.maps hx).1

lemma Tremor.win [Wall.CausalAPI] [PaneAPI] [SurfaceAPI] [CurvatureAPI]
    [Propagation] [Wall.FullAPI] [Piece.BasicAPI] [Piece.ConsumeAPI] [CopyStressAPI]
    (scene : LowerScene E ts R O o k c X μ r) (view : View ts R o c X μ W K v)
    (graph : RimGraph (W.rim v)) {f : Shoe} (booted : Booted W v f)
    {j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : Tremor n W W' D K) (hn : k + j + 10 ≤ n)
    (gleams : Ev (Gleams W' K v o R c)) :
    Ev (Win ts R O o k c f j ε (W'.data (tx 0))) := by
  have le : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr (by omega)
  have persists := booted.persists view.span hε (fun x hx =>
    (h.metric _ (view.inside hx)).of_le le)
  have center := h.center scene view.span view.inside view.data (by omega)
  obtain ⟨_, cp, mp⟩ := view.copy
  have pass := h.passes scene cp mp view.cover (by omega)
  filter_upwards [h.hosted (by omega) view, h.span view.span view.inside,
    h.like, persists, center, pass, gleams] with i host span like persist hit test gleam
  obtain ⟨g, hg⟩ := boot like.pane span (view.inside.mono_right h.sub)
    (by rw [like.rim]; exact graph)
  refine ⟨host.exists_universe, fun Y mg d => ?_⟩
  obtain ⟨e, copy, maps, floor⟩ := host.hosts Y mg d
  have cp := copy.mono view.inside.image_subset
  have sy := span.copy cp
  have whole := mg.full.whole sy (maps.comp view.inside)
  have rim := span.toFace.copy_rim cp
  have data := span.copy_data cp
  have rx := (rim.trans (like.rim v)).trans view.rim
  refine ⟨⟨scene.fits, ⟨_, hit _ _ whole data rx⟩, test _ _ mg copy maps⟩,
    g, e ∘ v, hg.valid, persist like.mark like.omega g hg,
    hg.lower mg sy ?_ data rim, gleam _ _ mg copy maps⟩
  -- The copied center is also to the future of the initial sheet.
  refine mapsTo_iff_image_subset.mpr
    (mg.whole.span_after sy whole.maps (θ := Classical.ofNonempty) ?_ ?_)
  · rw [← floor.image_eq]
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    have hi := view.maps hy
    have hp : v y = tx 0 x := copy.injOn hi.1 (view.bottom (mem_image_of_mem _ hx)) eq
    exact hi.2.1.ne' (by rw [hp, tx_zero])
  · unfold Wall.cut
    rw [rx, mg.slice.rim]
    exact scene.time _

/-! ## Light transfers too -/

lemma strip_window (hm : 0 < R.m) (q : cyl)
    (hq : cylRev q ∈ strip cylRev (o .past) R.m c) : q ∈ window o R c := by
  change |- - q.1 - o .past q.2| ≤ R.m * c at hq
  rw [neg_neg] at hq
  refine ⟨((o .past q.2 - q.1) / R.m, q.2), ?_, Prod.ext ?_ rfl⟩
  · change |(_ - _) / _| ≤ c
    rwa [abs_div, abs_of_pos hm, abs_sub_comm, div_le_iff₀' hm]
  · change o .past q.2 + (-1) * R.m * (_ / R.m) = _
    field_simp
    ring

lemma strip_margin (hm : 0 < R.m) (ho : Continuous (o .past)) :
    strip cylRev (o .past) R.m (c-1) ⊆ interior (strip cylRev (o .past) R.m c) := by
  intro q hq
  have ct : Continuous (fun z : cyl => |-z.1 - o .past z.2|) :=
    (continuous_fst.neg.sub (ho.comp continuous_snd)).abs
  exact mem_interior_iff_mem_nhds.mpr (ct.continuousAt (ge_mem_nhds (lt_of_le_of_lt hq
    (mul_lt_mul_of_pos_left (sub_one_lt _) hm))))

lemma Tremor.gleams [Ray.API] [Ray.StableAPI]
    (scene : LowerScene E ts R O o k c X μ r)
    (view : View ts R o c X μ W K v) (h : Tremor n W W' D K) (hn : 2 ≤ n) :
    Ev (Gleams W' K v o R c) := by
  obtain ⟨L, _, sub, lit⟩ := view.light
  have disk_sub : World.disk ⊆ disk :=
    fun _ hx => mem_disk.mpr (le_trans (b := World.rim) hx (by norm_num [World.rim]))
  have inc : L ⊆ K := fun _ hx => (sub hx).1
  have hv {A : Wall (flat 4)} (p : A.Pane ∞ D) :
      ∀ x ∈ v '' World.disk, A.reverse.h.time x (- tx 1 0) := by
    intro x hx
    apply (Cone.reverse_time ..).mpr
    rw [neg_neg]
    exact p.time _ (h.sub (inc (lit.1.image_subset hx)))
  have ev : Ev (Lit W'.reverse K v World.disk (strip cylRev (o .past) R.m c)) := by
    have le : 2 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
    refine lit.stable (W' := W'.reverse)
      h.pane.toLocal.reverse (inc.trans h.sub) ?_ _ (hv h.pane) ?_ ?_
      (fun x hx => (h.metric _ (inc hx)).of_le le)
      (strip_margin scene.pos (scene.fits.smooth _).continuous)
      (fun x hx => nhdsWithin_mono _ h.pane.tube.subset (sub hx).2.2)
    · have hc : IsCompact World.disk := isCompact_rad_le _
      exact hc.image_of_continuousOn (view.span.cd.continuousOn.mono disk_sub)
    · filter_upwards [h.like] with i hi
      exact ⟨hi.omega, congrArg (cylRev ∘ ·) hi.mark, hv hi.pane⟩
    · obtain ⟨_, s, g, r⟩ := h.halo
      exact ⟨_, inc.trans s, g.reverse.of_le le, r.mono (fun hx => hx.reverse.of_le le)⟩
  filter_upwards [ev] with i hi Y e mg cp mp
  exact (hi.copy cp.reverse mp).incoming mg.toLocal (strip_window scene.pos)

/-! ## The lower scene is secure -/

public theorem lowerAPI [Wall.CausalAPI] [Wall.FlowAPI] [Ray.API] [Ray.StableAPI]
    [PaneAPI] [SurfaceAPI] [CurvatureAPI] [Propagation] [Wall.FullAPI]
    [Piece.BasicAPI] [Piece.ConsumeAPI] [CopyStressAPI] [Gloss] [CompatibleAPI] [InitialAPI] :
    LowerAPI where
  secure {E ts R O o k c X μ r} scene := by
    obtain ⟨W, K, v, view⟩ := open_view scene
    have graph : RimGraph (W.rim v) := ⟨_, Set.ext fun q => view.span.mem_range_rim q⟩
    obtain ⟨_, pane, sub⟩ := view.patch
    obtain ⟨f, booted⟩ := boot pane view.span (view.inside.mono_right sub) graph
    have lower := booted.lower scene.mg scene.span scene.maps view.data.symm view.rim.symm
    refine ⟨f, booted.valid, lower, fun j ε hε => ?_⟩
    obtain ⟨_, hA, pt, comp⟩ := scene.zone
    obtain ⟨_, hB, mem, sub, win⟩ := viewpoints view hA pt (Win ts R O o k c f j ε)
      (k+j+100) (fun _ _ h => h.win scene view graph booted hε (by omega)
        (h.gleams scene view (by omega)))
    refine ⟨_, hB, mem, fun d hd => ?_⟩
    obtain ⟨host, go⟩ := win d hd
    constructor
    · obtain ⟨Y, mg, data⟩ := host
      obtain ⟨g, ν, gv, close, low, light⟩ := (go Y mg data).2
      exact ⟨g, Y, ν, gv, close, data, low, light⟩
    · rintro Y mg rfl
      exact ⟨comp Y mg (sub hd), (go Y mg rfl).1⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.Stability.lowerAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Stability

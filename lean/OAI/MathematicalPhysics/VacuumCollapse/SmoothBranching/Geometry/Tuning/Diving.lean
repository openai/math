module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning.EdgeCourse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.BeaconAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SwimSheet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Raw crossing through the macro schedule

Implementation of `DiveAPI`: along a path of weak-tracking stations,

* near parameter zero the wrap around tangency pins gives crossing and,
  for smooth branch, the scan around north edges gives north edges when needed;
* choose a standard small crossing interval in parameter;
* on the compensating path back from its left endpoint we transfer strict
  edges (smooth) or a relay of pilots (creased);
* for split at left endpoint and for pilots we produce upper by hyperbolic
  tracking along a cycle of references. The sampled upper is also used to
  locate the root uniquely in ordinary (uncorrected) phase space,
  supporting path continuations in spite of no hypothesis of continuity
  along the path for the corrections.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning

set_option autoImplicit false

section

open Set Filter Topology Ultra Bichar Sphere World
open scoped Matrix.Norms.Elementwise ContDiff FastInstances FastInstances.Elementwise

/-- A diving family, bundling all data required by `Dive`. -/
structure Diving where
  crease : Bool
  J : ℕ
  K : Set (V 3)
  locus : Set (V 3)
  x : V 3
  seed : ℝ → ℝ → Met
  P : Hy ℝ
  g : Hy (ℝ → Met)
  U : Set (V 4)
  h : Dive crease J K locus x seed P g U

namespace Diving
open Ultra.Extensions

variable (d : Diving) {r u δ : ℝ}

abbrev ann : Set (V 4) := shell rim stop

lemma cage_sub : Pin.cage d.K ⊆ d.U := d.h.cage.sub.trans d.h.sub

lemma k_annulus : d.K ⊆ annulus :=
  fun _ hx => (Pin.cage_tx 0 _).mp (d.h.cage.sub ((Pin.cage_tx ..).mpr hx))

def later : Set ℝ := Ico (-3) 0

lemma later_path : later ⊆ path := fun _ hr =>
  ⟨le_trans (by norm_num) hr.1, hr.2.le.trans zero_le_one⟩

def reach (δ : ℝ) : Set ℝ := Icc (-3) (-δ)

lemma reached (hd : δ ∈ Ioc 0 1) : reach δ ⊆ later :=
  fun _ hr => ⟨hr.1, hr.2.trans_lt (neg_lt_zero.mpr hd.1)⟩

lemma ends (hd : δ ∈ Ioc 0 1) : -3 ∈ reach δ ∧ -δ ∈ reach δ :=
  have ht : -3 ≤ -δ := le_trans (by norm_num) (neg_le_neg hd.2)
  ⟨⟨le_rfl, ht⟩, ⟨ht, le_rfl⟩⟩

def seam (i : ℤ) : ℝ := i * L

lemma sample (hr : r ∈ path) (u) : EdgeSetup (d.seed r u) L rim stop d.J :=
  ⟨L_pos, d.h.steady _ _ hr L, by norm_num [rim], d.h.seed_setup _ _ hr,
    d.h.large, fun _ hz => (d.h.seed_cont _ _ hr _ (d.h.sub hz)).contDiffAt⟩

lemma standard (hr : r ∈ path) :
    ∃ c : Hy Corr, Swim (d.J+5) d.P (d.g r) c (d.seed r) d.U :=
  d.h.swim r r (ev_const.mpr hr) hr (.const _)

lemma op : IsOpen d.U :=
  (d.standard (right_mem_Icc.mpr (by norm_num))).choose_spec.isOpen

lemma sliced (hr : r ∈ path) (u z) (hz : z ∈ d.U) : Sliced (d.seed r u z) := by
  obtain ⟨_, hs⟩ := d.standard hr
  have ht : Tick d.P (u*d.P) u := by
    refine ⟨0, (Near.const u).congr ?_⟩
    filter_upwards [hs.pos] with _ hp
    rw [mul_div_cancel_right₀ _ hp.ne', Int.cast_zero, sub_zero]
  exact ((hs.plus ht).regular z hz).sliced

lemma parameter_limit (hr : r ∈ path) {r' u' : Hy ℝ}
    (hn : Near (𝓝[path] r) r') (hu : Near (𝓝 u) u') :
    EdgeLimit uf (fun _ => d.seed r' u') (d.seed r u) L rim stop d.J where
  seed := d.sample hr u
  setup := hn.mem_of_within.mono fun hr => d.sample hr _
  strong := by
    have hn' : Near (𝓝[path ×ˢ univ] (r,u)) (r',u') :=
      (hn.of_within.prodMk hu).within (hn.mem_of_within.mono fun hr => ⟨hr, trivial⟩)
    exact ⟨_, d.op, d.h.sub,
      fun _ hz => (d.h.seed_cont _ _ hr _ hz).reindex hn'.tendsto, d.sliced hr _,
      hn.mem_of_within.mono fun hr => d.sliced hr _⟩

lemma phase_limit (hr : r ∈ path) {u' : Hy ℝ} (hn : Near (𝓝 u) u') :
    EdgeLimit uf (fun _ => d.seed r u') (d.seed r u) L rim stop d.J :=
  d.parameter_limit hr ((Near.const _).within (ev_const.mpr hr)) hn

def marker (r u : ℝ) : Phase := Classical.epsilon (Upper (d.seed r u) d.K)

lemma upper (hr : r ∈ later) (u) : Upper (d.seed r u) d.K (d.marker r u) :=
  Classical.epsilon_spec ((d.h.course _ _ (later_path hr)).upper hr)

lemma marker_periodic (hr : r ∈ path) : Function.Periodic (d.marker r) 1 :=
  (d.h.periodic _ hr).comp (fun g => Classical.epsilon (Upper g d.K))

lemma marker_near (hr : r ∈ later) {r' u' : Hy ℝ}
    (hn : Near (𝓝[later] r) r') (hu : Near (𝓝 u) u') :
    Near (𝓝 (d.marker r u)) (d.marker r' u') := by
  obtain ⟨_, hs, hp⟩ := (d.parameter_limit (later_path hr)
    (hn.mono (nhdsWithin_mono r later_path)) hu).plus
  obtain ⟨_, he, hf, hn', -⟩ := fixed_limit d.h.cage.compact (d.h.cage.sub.trans hs)
    hp.toLite (ei := d.marker r' u')
    (hn.mem_of_within.mono fun h => (d.upper h _).up)
    (hn.mem_of_within.mono fun h => (d.upper h _).fixed)
  rwa [(d.upper hr u).uniq _ hf he] at hn'

def aim (P r : ℝ) (i : ℤ) : Phase := d.marker r (seam i / P)

/-! ## A classical certificate

A fixed tube around the desired seam samples designates a unique
upper root along the reach for access from the split endpoint.
-/

/-- Closed condition distinguishing a root tracking the phase samples. -/
structure Tag (P ρ r : ℝ) (g : Met) (e : Phase) : Prop where
  up : Pin.Up g P d.K e
  close : ∀ i, dist (pRay g 0 e (seam i)) (d.aim P r i) ≤ ρ

structure Link (P ρ r : ℝ) (g : Met) (e : Phase) : Prop
    extends d.Tag P ρ r g e where
  lt : mult g 0 e P < 1
  enclosed : Pin.Trapped g (interior d.K) e
  hand : d.crease = true → r = -3 → Hand P g e.1 d.x

/-- A candidate for `Crosses` with a designated upper ray on each station
throughout the reach (part of the path used for access up to split).
Single family; fields do not refer to the actual swimming sequence. -/
structure Lot (δ P : ℝ) (g : ℝ → Met) (ρ : ℝ) : Prop where
  size : δ ∈ Ioc 0 1
  setup : ∀ r ∈ path, EdgeSetup (g r) P rim stop d.J
  cont : ∀ r ∈ path, TendsCOn 2 (𝓝[path] r) g (g r) d.U
  collar : ∃ W, IsOpen W ∧ ann ⊆ W ∧ W ⊆ d.U ∧
    ∀ r ∈ path, ∀ z ∈ W, Sliced (g r z)
  good : ∀ r ∈ Icc (-δ) δ, EGood (g r) P rim stop d.crease d.J d.K d.locus
  clear : Pin.Clear (g δ) P d.K
  strict : d.crease = false → ∀ r ∈ Icc (-4) (-δ), StrictEdge (g r) rim stop d.J
  pilot : d.crease = true → ∀ r ∈ Icc (-4) (-3), Pilot P (g r) d.x
  link : ∀ r ∈ reach δ, ∃ e, d.Link P ρ r (g r) e
  unique : ∀ r ∈ reach δ, ∀ e f, d.Tag P ρ r (g r) e → d.Tag P ρ r (g r) f → e = f

namespace Lot

variable {d} {P ρ : ℝ} {g : ℝ → Met}
    (p : d.Lot δ P g ρ)
include p

lemma sub : reach δ ⊆ path := (reached p.size).trans later_path

lemma split : ∃ e, Pin.Split (g (-δ)) P d.K e := by
  obtain ⟨_, he⟩ := p.link _ (ends p.size).2
  rcases (p.good _ (left_mem_Icc.mpr (neg_le_self p.size.1.le))).crossing.cases_up he.up with hs|ht
  · exact ⟨_, hs⟩
  · exact (he.lt.ne ht.neutral).elim

lemma continuous {e : ℝ → Phase} (he : ∀ r ∈ reach δ, d.Link P ρ r (g r) (e r)) :
    ContinuousOn e (reach δ) := by
  intro r hr
  refine tendsto_iff_near.mpr fun s hn => ?_
  have hr' := p.sub hr
  obtain ⟨W, ho, hw, hw', hs⟩ := p.collar
  have hn' := hn.mono (nhdsWithin_mono r p.sub)
  have hg : Lite uf (fun _ => g s) (g r) W :=
    (edge_strong ho
      (fun _ hz => (p.cont r hr' _ (hw' hz)).reindex hn'.tendsto)
      (hs r hr') (hn'.mem_of_within.mono fun h => hs _ h)).toLite
  have hK := d.h.cage.sub.trans hw
  obtain ⟨_, hu, he'⟩ := Pin.Limits.up_limit d.h.cage.compact hK hg (ei := e s)
    (hn.mem_of_within.mono fun h => (he _ h).up)
  rw [p.unique r hr _ _ (he r hr).toTag ⟨hu, ?_⟩]
  · exact he'
  · intro i
    have hm := d.marker_near (reached p.size hr)
      (hn.mono (nhdsWithin_mono r (reached p.size))) (.const (seam i / P))
    have hray := Pin.Limits.near_pRay hg ((hu.stays (seam i)).mono hK) (.const _) he' (.const _)
    exact (hray.dist hm).le (.const _) (hn.mem_of_within.mono fun h => (he _ h).close i)

lemma crosses [BeaconAPI] : Crosses d.crease d.J d.K d.locus d.x P g δ where
  good := p.good
  clear := p.clear
  split := p.split
  strict := p.strict
  pilot := p.pilot
  guide hc f hf := by
    choose! e he using p.link
    have hcont := p.continuous he
    have hb := buoy_root_compact (g := g) (P := P) (S := reach δ) isCompact_Icc
      (fun _ hr _ hz => (p.cont _ (p.sub hr) _ (d.h.sub hz)).reindex
        (tendsto_id.mono_left (nhdsWithin_mono _ p.sub)))
      (fun _ hr => (p.setup _ (p.sub hr)).pin ⟨ring3_compact .., subset_rfl⟩) hcont
      (fun _ hr => ⟨(he _ hr).enclosed.within (interior_mono d.k_annulus), (he _ hr).up.fixed⟩)
      (fun _ hr => (he _ hr).lt)
    obtain ⟨hl, hr⟩ := ends p.size
    obtain rfl := hf.uniq _ (he _ hr).up
    have hh := ((he _ hl).hand hc rfl).from_buoy (p.setup _ (p.sub hl)).setup
    filter_upwards [hb, hh] with ε hb hh
    exact ⟨fun r => buoy (e r) ε, rfl, continuous_buoy.comp_continuousOn
      (hcont.prodMk (continuousOn_const (c := ε))),
      fun _ hr => (hb _ hr).1, hh (hb _ hl).1.mem⟩

end Lot

/-! ## Viewing a point in the dive -/

/-- Path parameter sequence and limiting path position. -/
structure Point (d : Diving) where
  r : Hy ℝ
  lim : ℝ
  near : Near (𝓝[path] lim) r

namespace Point
open SmoothBranching.Extensions

variable {d} (p : d.Point)

lemma mem : Ev (p.r ∈ path) := p.near.mem_of_within

lemma lim_mem : p.lim ∈ path := p.near.of_within.closed isClosed_Icc p.mem

abbrev g : Hy Met := d.g p.r
abbrev seed : ℝ → Met := d.seed p.lim

def c : Hy Corr :=
  (d.h.swim p.r p.lim p.mem p.lim_mem p.near.of_within).choose

lemma swim : Swim (d.J+5) d.P p.g p.c p.seed d.U :=
  (d.h.swim p.r p.lim p.mem p.lim_mem p.near.of_within).choose_spec

lemma lite : Lite uf @p.g (p.seed 0) d.U := by
  have ht : Tick d.P 0 0 := ⟨0, by simpa using Near.const (0 : ℝ)⟩
  simpa using (p.swim.plus ht).toLite

lemma setup : Ev (EdgeSetup p.g d.P rim stop d.J) := by
  filter_upwards [p.swim.pos, p.swim.periodic, p.swim.regular, d.h.setup, p.mem]
    with _ hP hp hr hs hm
  exact ⟨hP, hp, by norm_num [rim], hs _ hm, d.h.large,
    fun _ hz => (hr _ (d.h.sub hz)).1⟩

lemma view (z : Hy (V 4)) {x : V 3} (hx : x ∈ annulus) (hz : Near (𝓝 x) (sp z)) :
    Ev (Sliced (p.g z)) ∧ ∃ u, Near (𝓝 (p.seed u (tx 0 x))) (p.g z) := by
  have hx' : tx 0 x ∈ d.U := d.h.sub ((shell_mem_tx ..).mpr hx)
  have hn : Near (𝓝 (tx 0 x)) (tx 0 (sp z)) :=
    ((Near.const _).prodMk hz).map_nhds (txCLE 3).continuous.continuousAt
  obtain ⟨u, ht⟩ := exists_tick d.P (z 0)
  have hp := p.swim.plus ht
  have he : Ev (shift (z 0) p.g (tx 0 (sp z)) = p.g z) := by
    filter_upwards with _
    rw [shift, Sheet.tx_translate, zero_add, tx_sp]
  refine ⟨?_, u, ((hp.metric _ hx').near hn).congr he⟩
  have hs := hn.index_pair.tendsto.eventually (hp.eventually_regular _ hx')
  filter_upwards [he, hs] with _ he hs
  exact he ▸ hs.sliced

lemma vertical (hv : ∀ u, Vertical (p.seed u) d.x) : Ev (Vertical p.g d.x) := by
  have h : Ev (∀ t, (Lor.ofSlice p.g).time (tx t d.x) (tx 1 0)) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨u, hn⟩ := (p.view (tx t d.x) (hv 0).mem (by simpa using Near.const d.x)).2
    have hh := (hv u).time 0
    exact ((hn.tendsto.bil tendsto_const_nhds tendsto_const_nhds).eventually
      (gt_mem_nhds hh.1)).mono fun _ h => ⟨h, hh.2⟩
  exact h.mono fun h => ⟨(hv 0).mem, h⟩

lemma course (u) : Course d.crease d.J d.K d.locus d.x p.lim (p.seed u) :=
  d.h.course _ _ p.lim_mem

lemma pilot [Lor.PathTheory] (hc : d.crease = true) (hr : p.lim ≤ -3) : Ev (Pilot d.P p.g d.x) := by
  filter_upwards [p.vertical (fun u => (p.course u).vertical hc hr), p.swim.pos] with _ hv hp
  exact hv.pilot hp

lemma clear (hr : 0 < p.lim) : Ev (Pin.Clear p.g d.P d.K) := by
  refine ev_not.mpr fun h => ?_
  obtain ⟨_, he⟩ := ev_exists.mp h
  obtain ⟨_, ht, -⟩ := Pin.Limits.trapped_limit_impl d.h.cage.compact d.cage_sub p.lite
    (he.mono fun he => he.toTrapped)
  exact (p.course 0).free hr ⟨_, ht⟩

end Point

lemma all_points (f : Hy (ℝ → Prop)) (h : ∀ p : d.Point, Ev (f p.r)) :
    Ev (∀ r ∈ path, f r) := by
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  obtain ⟨_, -, hn⟩ := isCompact_Icc.exists_near hr
  exact h ⟨_, _, hn.within hr⟩

lemma collar :
    Ev (∃ W, IsOpen W ∧ ann ⊆ W ∧ W ⊆ d.U ∧
      ∀ r ∈ path, ∀ z ∈ W, Sliced (d.g r z)) := by
  obtain ⟨ε, he⟩ := exists_near (𝓝[>] (0 : ℝ))
  let Z : Hy (Set (V 3)) := ⋃ x ∈ annulus, Metric.ball x ε
  have h : Ev (∀ r ∈ path, ∀ z, sp z ∈ Z → Sliced (d.g r z)) := by
    refine d.all_points _ fun p => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have he' : Ev (∃ x ∈ annulus, dist (sp z) x < ε) := hz.mono fun hz => by
      obtain ⟨_, hx, hz⟩ := mem_iUnion₂.mp hz
      exact ⟨_, hx, hz⟩
    obtain ⟨x, hx⟩ := ev_exists.mp he'
    obtain ⟨_, hx', hn⟩ := (ring3_compact rim stop).exists_near (x := x) (hx.mono fun h => h.1)
    have ht : Near (𝓝 0) (dist x (sp z)) :=
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (hx.mono fun h => (dist_comm _ _).trans_le h.2.le) he.of_within.tendsto
    exact (p.view z hx' (hn.trans_dist ht)).1
  filter_upwards [h, he.mem_of_within] with _ h he
  have ho : IsOpen Z := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  exact ⟨_, (ho.preimage continuous_sp).inter d.op, fun _ hz =>
      ⟨mem_iUnion₂.mpr ⟨_, hz, Metric.mem_ball_self he⟩, d.h.sub hz⟩,
    inter_subset_right, fun _ hr _ hz => h _ hr _ hz.1⟩

/-! ## Transferring edges along the cycle -/

def loop (i : Hy ℤ) : ℝ := (exists_tick d.P (seam i)).choose

lemma tick (i : Hy ℤ) : Tick d.P (seam i) (d.loop i) := (exists_tick ..).choose_spec

lemma constant_of_periodic {α : Type*} {f : ℝ → α}
    (h : ∀ a : ℝ, 0 < a → Function.Periodic f a) (x y) :
    f x = f y := by
  have ht {x y} (hxy : x < y) : f y = f x := by
    simpa using h (y-x) (sub_pos.mpr hxy) x
  rcases lt_trichotomy x y with h|rfl|h
  · exact (ht h).symm
  · rfl
  · exact ht h

namespace Point

variable {d} (p : d.Point)

def scan : Scan where
  a := rim
  b := stop
  J := d.J
  L := L
  g := p.g
  c := p.c
  P := d.P
  high := False
  seed i := p.seed (d.loop i)
  template _ := d.sample p.lim_mem _
  setup := p.setup
  periods := d.h.periods
  corr_period := p.swim.periodic_corr
  corr_reg := ((p.swim.of_le (show d.J+4 ≤ d.J+5 by omega)).regular).mono
    fun h _ hz => (h _ (d.h.sub hz)).2
  weak i := ⟨_, d.h.sub, (p.swim.plus (d.tick i)).toWeak⟩
  higher _ := False.elim

abbrev sheet (u) := edge (p.seed u) rim stop
abbrev sink (u) := (p.sheet u).poleS (p.seed u)

lemma located [Lor.PathTheory] [EdgeFacts] [Sheet.RayAPI]
    (he : ∀ u, HasEdge (p.seed u) rim stop d.J)
    (hc : ∀ {u : ℝ} {v : Hy ℝ}, Near (𝓝 u) v →
      EdgeConvergence uf (fun _ => p.seed v) (p.seed u) rim stop d.J) :
    p.scan.Located := by
  have hs (u) := d.h.steady _ u p.lim_mem
  have hc' (u) : TendsCOn 1 (𝓝 u) (fun v => (p.sheet v).state) (p.sheet u).state
      {y | rad y.2 = 1} := by
    exact fun _ hz => (TendsCAt.of_near ((hc (.const u) _ hz).contDiffAt)
      (fun _ hn => hc hn _ hz)).of_le
      (by exact_mod_cast le_trans (by norm_num) d.h.large : (1:ℕ∞ω) ≤ d.J)
  obtain ⟨_, hr, hm⟩ := p.swim.models (h := p.sheet) (k := 0) (by omega)
    (fun u => (he u).toValid) (fun u => ⟨_, (he u).periodic L_pos (hs u _)⟩)
    (fun u a => (he u).shift_eq (hs u a)) hc'
    (fun u _ _ _ => d.h.sub (interior_subset ((he u).pt_interior (he u).toValid ..)))
    ((d.h.periodic _ p.lim_mem).comp (fun g => edge g rim stop))
  exact ⟨_, hr.mono fun h => h.1.sheet, fun i => (hm _ _ (d.tick i)).locates⟩

lemma centered (hr : p.lim = 0) (u) :
    EGood (p.seed u) L rim stop d.crease d.J d.K d.locus ∧
      ∃ e, Pin.Tangency (p.seed u) L d.K e :=
  (p.course u).center hr

lemma wrapped (hr : p.lim = 0) : p.scan.Wrapped d.K := by
  refine ⟨d.h.cage, fun i => ?_⟩
  obtain ⟨_, ht⟩ := (p.centered hr (d.loop i)).2
  exact ⟨_, ht, _, fun t => (ht.stays t).mono d.cage_sub, p.swim.plus (d.tick i)⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]
    [Pin.WrapAPI]

lemma strict (hc : d.crease = false) (hr : p.lim < 0) :
    Ev (StrictEdge p.g rim stop d.J) := by
  have he (u) := (p.course u).strict hc hr
  have hl := p.located (fun u => (he u).toHasEdge) fun hn =>
    ((d.phase_limit p.lim_mem hn).absolute.strict (he _)).2
  exact (Scan.strict (fun _ => he _) hl).1

lemma locators (hr : p.lim = 0) : p.scan.Locators d.crease := by
  intro hc _
  have hu (u) : ∃ e, Pin.Up (p.seed u) L d.K e :=
    (p.centered hr u).2.imp fun _ ht => ht.toUp
  have he (u) : ∃ e, NorthEdge (p.seed u) rim stop d.J e :=
    (hu u).imp fun _ ht => (p.centered hr u).1.north _ ht hc
  have hl {u} {v : Hy ℝ} (hn : Near (𝓝 u) v) :=
    (d.phase_limit p.lim_mem hn).north d.h.cage (hc ▸ (p.centered hr u).1.toHealthy)
      (Eventually.of_forall fun _ => hu _)
  refine ⟨p.located (fun u => (he u).choose_spec.toHasEdge) (fun hn => (hl hn).1), ?_⟩
  have hs (u a) : p.sink u a = p.sink u 0 := by
    refine constant_of_periodic (fun b hb => ?_) a 0
    have hs : EdgeSetup (p.seed u) b rim stop d.J :=
      { d.sample p.lim_mem u with pos := hb, period := d.h.steady _ _ p.lim_mem _ }
    exact ((he u).choose_spec.south hs).2
  have hc : Continuous (fun u => p.sink u 0) := by
    refine continuous_iff_continuousAt.mpr fun _ => tendsto_iff_near.mpr fun _ hn => ?_
    simpa using (hl hn).2 0 0 (.const _)
  obtain ⟨q, hp, hf⟩ := tick_follows hc ((d.h.periodic _ p.lim_mem).comp
    (fun g => (edge g rim stop).poleS g 0)) p.swim.big
  refine ⟨q, hp, fun i => ?_⟩
  change Sheet.Follows q _ (p.sink (d.loop i))
  rw [show p.sink (d.loop i) = _ from funext (hs _)]
  exact hf _ _ (d.tick i)

lemma good (hr : p.lim = 0) :
    Ev (EGood p.g d.P rim stop d.crease d.J d.K d.locus) :=
  (p.wrapped hr).route.good (fun _ => (p.centered hr _).1) (p.locators hr)

end Point

/-! ## Shooting through the seams

Corrected rays in projective coordinates will be used for cyclic
tracking. We collect the single-metric facts first.
-/

abbrev pack (c : Corr) (t : ℝ) (e : Phase) : Phase := normed (c.dress t e)
abbrev unpack (c : Corr) (t : ℝ) (e : Phase) : Phase := normed (c.undress t e)

section
variable {c : Corr} {s t : ℝ} {e : Phase} {g : Met}

lemma unpack_pack (h : c.Fiber (tx t e.1)) : unpack c t (pack c t e) = normed e := by
  have hf : c.symm.Fiber (tx t (c.dress t e).1) := h.symm
  exact hf.dress_normed.trans (congrArg normed h.undress_dress)

lemma pack_return (h : c.Fiber (tx t (pRay g s (unpack c s e) t).1)) :
    pcRay g c s e t = pack c t (pRay g s (unpack c s e) t) := by
  rw [unpack, pRay_normed] at h ⊢
  exact (h.dress_normed (e := ray g s _ t)).symm

end

/-- An edge in the shooting chain. -/
structure Segment (g : Met) (K : Set (V 3)) (s : ℝ) (x : Phase) (t : ℝ) (y : Phase) : Prop where
  through : Through g (Pin.cage K) s x t
  endpt : pRay g s x t = y
  lt : mult g s x t < 1

@[simp] lemma seam_zero : seam 0 = 0 := by simp [seam]

lemma seam_succ (i) : seam (i+1) = L + seam i := by
  simp [seam, add_mul, add_comm]

section
variable {g : Met} {K : Set (V 3)} {P : ℝ} {n : ℕ} {e : Phase}

lemma Segment.trans {x y z} {s t u} (h : Segment g K s x t y) (h' : Segment g K t y u z) :
    Segment g K s x u z := by
  obtain rfl := h.endpt
  have ht := h.through.p_iff.mp h'.through
  refine ⟨ht, (h.through.lives.p_comp ht.lives).symm.trans h'.endpt, ?_⟩
  rw [← h.through.lives.mult_p_comp ht.lives]
  exact (mul_lt_of_lt_one_right h.through.lives.mult_pos h'.lt).trans h.lt

lemma seam_period (hp : seam n = P) (i : ℤ) : seam (i + n) = seam i + P := by
  simp only [← hp, seam, Int.cast_add, add_mul]

def courseOf (g : Met) (e : Phase) (i : ℤ) : Phase :=
  pRay g 0 e (seam i)

lemma periodic_course (he : Pin.Root g P K e) (hg : shift P g = g) (hp : seam n = P) :
    Function.Periodic (courseOf g e) (n : ℤ) := by
  intro i
  rw [courseOf, seam_period hp, he.periodic_impl hg]
  rfl

lemma assemble {x : ℤ → Phase} (hg : shift P g = g) (hp : seam n = P) (hn : 0 < n)
    (hx : Function.Periodic x (n : ℤ))
    (hs : ∀ i, Segment g K (seam i) (x i) (seam (i+1)) (x (i+1))) :
    Pin.Root g P K (x 0) ∧ mult g 0 (x 0) P < 1 ∧ courseOf g (x 0) = x := by
  have hm (m : ℕ) (hm : 1 ≤ m) : Segment g K 0 (x 0) (seam m) (x m) := by
    induction m, hm using Nat.le_induction with
    | base => simpa using hs 0
    | succ m _ ih => simpa using ih.trans (hs m)
  have h := hm n hn
  rw [hp, show x n = x 0 by simpa using hx 0] at h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hP : 0 < P := hp ▸ mul_pos (Int.cast_pos.mpr hn') L_pos
  have he := Pin.roots_api.of_shot hP hg h.through h.endpt
  refine ⟨he, h.lt, ?_⟩
  funext i
  obtain ⟨k, hk⟩ := exists_lt_nsmul hn' (-i)
  rw [nsmul_eq_mul] at hk
  rw [← (periodic_course he hg hp).nat_mul k i, ← hx.nat_mul k i]
  let m := (i + (k:ℤ)*n).toNat
  have hm' : (m:ℤ) = _ := Int.toNat_of_nonneg (by omega)
  rw [← hm']
  exact (hm _ (by omega)).endpt

def step (g : Met) (c : Corr) (i : ℤ) (e : Phase) : Phase :=
  pcRay g c (seam i) e (seam (i+1))

def press (c : Corr) (x : ℤ → Phase) (i : ℤ) := pack c (seam i) (x i)
def release (c : Corr) (x : ℤ → Phase) (i : ℤ) := unpack c (seam i) (x i)

variable {c : Corr}
    (hg : shift P g = g)
    (hc : c.shift P = c)
    (hp : seam n = P)

include hg hc hp in
lemma periodic_step : Function.Periodic (step g c) (n : ℤ) := by
  intro i
  funext e
  rw [step, add_right_comm i _ 1, seam_period hp, seam_period hp, ← pcRay_shift, hg, hc]
  rfl

include hc hp in
lemma periodic_release {x} (hx : Function.Periodic x (n : ℤ)) :
    Function.Periodic (release c x) (n : ℤ) := by
  intro i
  rw [release, unpack, seam_period hp, ← Corr.shift_undress, hc, hx]
  rfl

include hg hc hp in
lemma chain (hf : ∀ z ∈ Pin.cage K, c.Fiber z) (he : Pin.Root g P K e) :
    Pin.Tracking.Chain n (step g c) (press c (courseOf g e)) ∧
      release c (press c (courseOf g e)) 0 = e := by
  let x := courseOf g e
  have hb (i) : c.Fiber (tx (seam i) (x i).1) :=
    hf _ ((Pin.cage_tx ..).mpr (he.pos_mem _))
  have h (i) : unpack c (seam i) (press c x i) = x i :=
    (unpack_pack (hb i)).trans (normed_normed _)
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, (h 0).trans ?_⟩
  · rw [press, pack, periodic_course he hg hp, seam_period hp, ← Corr.shift_dress, hc]
    rfl
  · have hr : pRay g (seam i) (unpack c (seam i) (press c x i)) (seam (i+1)) = x (i+1) := by
      rw [h]
      exact (he.goes _).p_comp (he.goes _)
    symm
    change pcRay _ _ _ (press c x i) _ = pack _ _ (x _)
    rw [pack_return, hr]
    rw [hr]
    exact hb _
  · change pRay g 0 e (seam 0) = e
    rw [seam_zero, he.at_zero]

end

lemma segment {g : Met} {K : Set (V 3)} {x : ℤ → Phase} {c : Corr} {i : ℤ}
    (hf : ∀ z ∈ Pin.cage K, c.Fiber z)
    (hx : x (i+1) = step g c i (x i))
    (ht : Through (shift (seam i) g) (Pin.cage K) 0 (release c x i) L)
    (hm : mult (shift (seam i) g) 0 (release c x i) L < 1) :
    Segment g K (seam i) (release c x i) (seam (i+1)) (release c x (i+1)) := by
  have h := (through_shift _ (Pin.cage_add_tx _)).mp ht
  rw [mult_shift] at hm
  rw [zero_add, ← seam_succ] at h hm
  refine ⟨h, ?_, hm⟩
  have hf' := hf _ (h.mem _ right_mem_uIcc)
  symm
  unfold release
  rw [hx, step, pack_return hf', unpack_pack]
  · exact normed_normed _
  · exact hf'

lemma periodic_aim (hr : r ∈ path) {P : ℝ} {n : ℕ}
    (hp : seam n = P) (hP : P ≠ 0) :
    Function.Periodic (d.aim P r) (n : ℤ) := by
  intro i
  rw [aim, seam_period hp, add_div, div_self hP, d.marker_periodic hr]
  rfl

/-! ## Tracking the upper pin -/

lemma pack_near {c : Hy Corr} {U : Set (V 4)} {e : Phase} {z : Hy Phase}
    (h : TendsCorr uf @c Corr.unit U)
    (he : rad e.2 = 1)
    (hu : tx 0 e.1 ∈ U)
    (hn : Near (𝓝 e) z) :
    Near (𝓝 e) (pack c 0 z) ∧ Near (𝓝 e) (unpack c 0 z) := by
  have hp := rad_pos_iff.mp (he.symm ▸ zero_lt_one)
  have hx : Near (𝓝 e) (c.dress 0 z) := h.tendsto_dress hu hp tendsto_const_nhds hn.tendsto
  have hy : Near (𝓝 e) (c.undress 0 z) := h.tendsto_undress hu hp tendsto_const_nhds hn.tendsto
  have hc := (cd_normed (n := 1) hp).continuousAt
  exact ⟨normed_eq he ▸ hx.map_nhds hc, normed_eq he ▸ hy.map_nhds hc⟩

def n : Hy ℕ := Classical.epsilon fun n : ℕ => seam n = d.P

lemma periods : Ev (seam d.n = d.P) := by
  filter_upwards [d.h.periods] with _ hp
  exact Classical.epsilon_spec (by simpa [seam] using hp)

lemma n_pos : Ev (0 < d.n) := by
  obtain ⟨_, hs⟩ := d.standard (right_mem_Icc.mpr (by norm_num))
  filter_upwards [d.periods, hs.pos] with _ he hp
  exact Nat.pos_of_ne_zero fun hn => hp.ne (by rw [← he, hn]; simp)

namespace Point

variable {d} (p : d.Point)

abbrev target (u : ℝ) : Phase := d.marker p.lim u
abbrev goal : Hy (ℤ → Phase) := d.aim d.P p.r

include p

lemma tick_add {i : Hy ℤ} (ht : Tick d.P (seam i) u) (j : ℤ) :
    Tick d.P (seam (i+j)) u := by
  have ha := ht.add_left p.swim.big (.const (seam j))
  simpa only [seam, Int.cast_add, add_mul, add_comm] using ha

lemma fiber : Ev (∀ z ∈ Pin.cage d.K, p.c.Fiber z) :=
  p.swim.regular.mono fun h _ hz =>
    (Eventually.self_of_nhds (h _ (d.cage_sub hz)).2).1

def Late : Prop := Ev (p.r ∈ later) ∧ p.lim ∈ later

namespace Late

variable {p} (hl : p.Late)
include hl

lemma upper (u) : Upper (p.seed u) d.K (p.target u) := d.upper hl.2 _

lemma through (u) :
    Through (p.seed u) d.U 0 (p.target u) L :=
  ((hl.upper u).up.stays _).mono d.cage_sub

lemma tends {i : Hy ℤ} (ht : Tick d.P (seam i) u) :
    TendsCAt 1 uf (fun _ => step p.g p.c i)
      (fun e => pRay (p.seed u) 0 e L) (p.target u) := by
  have h : TendsCAt 1 uf (fun _ e => ((0:ℝ),e,L)) (fun e => (0,e,L)) (p.target u) :=
    tendsCAt_fixed.prodMk (tendsCAt_id.prodMk tendsCAt_fixed)
  have hc := h.andThen ((p.swim.plus ht).proj _ (hl.through u))
  unfold step
  simpa only [seam_succ, inputs, pcRay_shift, zero_add] using hc

lemma aim_near {i : Hy ℤ} (ht : Tick d.P (seam i) u) :
    Near (𝓝 (p.target u)) (p.goal i) := by
  obtain ⟨j, hj⟩ := ht
  refine (d.marker_near hl.2 (p.near.of_within.within hl.1) hj).congr ?_
  filter_upwards [p.mem] with _ hr
  simpa only [goal, aim, zsmul_eq_mul, mul_one] using
    (d.marker_periodic hr).sub_zsmul_eq (x := seam i / d.P) j

/-- Cyclic IFT setting, for the corrected projective seam steps. -/
lemma cycle :
    Pin.Tracking.Cycle d.n (step p.g p.c) p.goal where
  pos := d.n_pos
  period := by
    filter_upwards [p.swim.periodic, p.swim.periodic_corr, d.periods] with _ hg hc hp
    exact periodic_step hg hc hp
  guide := by
    filter_upwards [p.mem, d.periods, p.swim.pos] with _ hr hp hP
    exact d.periodic_aim hr hp hP.ne'
  frozen i := by
    have hu := hl.upper (d.loop i)
    refine ⟨_, _, hu.up.fixed, hu.side.full hu.up.toRoot hu.lt, fun j => ?_⟩
    have ht := p.tick_add (d.tick i) j
    exact ⟨hl.aim_near ht, hl.tends ht⟩

end Late

def Shadows (x : Hy (ℤ → Phase)) : Prop :=
  ∀ {i : Hy ℤ} {u : ℝ}, Tick d.P (seam i) u → Near (𝓝 (p.target u)) (x i)

variable {p} {x : Hy (ℤ → Phase)}

lemma Shadows.congr (hx : p.Shadows x) {y : Hy (ℤ → Phase)} (he : Ev (x = y)) :
    p.Shadows y := fun ht => (hx ht).congr (he.mono fun h => congrFun h _)

namespace Late

variable (hl : p.Late)
include hl

lemma shadows_iff :
    p.Shadows x ↔ ∀ i : Hy ℤ, Near (𝓝 0) (dist (x i) (p.goal i)) := by
  refine ⟨fun hx i => ?_, fun hx i u ht => (hl.aim_near ht).trans_dist ?_⟩
  · have ht := d.tick i
    simpa using (hx ht).dist (hl.aim_near ht)
  · exact (hx i).congr (Eventually.of_forall fun _ => dist_comm ..)

lemma dress (hx : p.Shadows x) :
    p.Shadows (press p.c x) ∧ p.Shadows (release p.c x) := by
  have h {i : Hy ℤ} {u} (ht : Tick d.P (seam i) u) :=
    pack_near (p.swim.plus ht).corr (hl.upper u).up.unit
      (d.cage_sub ((Pin.cage_tx ..).mpr (hl.upper u).up.here)) (hx ht)
  simp only [pack, unpack, Corr.shift_dress, Corr.shift_undress, zero_add] at h
  exact ⟨fun ht => (h ht).1, fun ht => (h ht).2⟩

lemma exists_root :
    ∃ e : Hy Phase, Ev (Pin.Root p.g d.P (interior d.K) e ∧ mult p.g 0 e d.P < 1) ∧
      p.Shadows (courseOf p.g e) := by
  obtain ⟨x, hc, hx⟩ := hl.cycle.shadow
  let y : Hy (ℤ → Phase) := release p.c x
  have hy : p.Shadows y := (hl.dress (hl.shadows_iff.mpr hx)).2
  have hs : Ev (∀ i, Segment p.g (interior d.K) (seam i) (y i) (seam (i+1)) (y (i+1))) := by
    refine ev_forall.mpr fun i => ?_
    have ht := d.tick i
    have hg := (p.swim.plus ht).toLite
    have hu := hl.upper (d.loop i)
    have he := Pin.Limits.ev_through hg d.cage_sub (hu.enclosed.stays L) (hy ht)
    have hm := (Pin.Limits.near_mult hg (hl.through _) (.const _) (hy ht) (.const _)).ev_lt
      (.const _) hu.lt
    filter_upwards [p.fiber, hc, he, hm] with _ hf hc he hm
    exact segment (fun _ hz => hf _ (Pin.cage_subset interior_subset hz)) (hc.2 i) he hm
  have h : Ev (Pin.Root p.g d.P (interior d.K) (y 0) ∧ mult p.g 0 (y 0) d.P < 1 ∧
      courseOf p.g (y 0) = y) := by
    filter_upwards [p.swim.periodic, p.swim.periodic_corr, d.periods, d.n_pos, hc, hs]
      with _ hg hp he hn hc hs
    exact assemble hg he hn (periodic_release hp he hc.1) hs
  exact ⟨_, h.mono fun h => ⟨h.1, h.2.1⟩, hy.congr (h.mono fun h => h.2.2.symm)⟩

lemma unique {ρ : Hy ℝ} (hr : Near (𝓝 0) ρ) {e f : Hy Phase}
    (he : Ev (d.Tag d.P ρ p.r p.g e)) (hf : Ev (d.Tag d.P ρ p.r p.g f)) :
    Ev (e = f) := by
  have hc {e : Hy Phase} (he : Ev (d.Tag d.P ρ p.r p.g e)) :
      Ev (Pin.Tracking.Chain d.n (step p.g p.c) (press p.c (courseOf p.g e)) ∧
        release p.c (press p.c (courseOf p.g e)) 0 = e) := by
    filter_upwards [p.swim.periodic, p.swim.periodic_corr, d.periods, p.fiber, he]
      with _ hg hp hP hf he
    exact chain hg hp hP hf he.up.toRoot
  have hs {e : Hy Phase} (he : Ev (d.Tag d.P ρ p.r p.g e)) :
      p.Shadows (press p.c (courseOf p.g e)) := by
    refine (hl.dress (hl.shadows_iff.mpr fun i => ?_)).1
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (he.mono fun he => he.close i) hr.tendsto
  have hu := hl.cycle.unique
    ((hc he).mono fun h => h.1) ((hc hf).mono fun h => h.1)
    (hl.shadows_iff.mp (hs he)) (hl.shadows_iff.mp (hs hf))
  filter_upwards [hc he, hc hf, hu] with _ he hf hu
  exact he.2.symm.trans ((congrArg (fun x => release p.c x 0) hu).trans hf.2)

lemma link [Lor.PathTheory] [BeaconAPI] {ρ : ℝ} (hr : 0 < ρ) :
    Ev (∃ e, d.Link d.P ρ p.r p.g e) := by
  obtain ⟨e, he, hs⟩ := hl.exists_root
  have hb : Ev (∀ i, dist (courseOf p.g e i) (p.goal i) ≤ ρ) :=
    ev_forall.mpr fun i => (hl.shadows_iff.mp hs i).mem (ge_mem_nhds hr)
  have he₀ : Near (𝓝 (p.target 0)) e :=
    have ht : Tick d.P (seam 0) 0 := ⟨0, by simpa using Near.const (0:ℝ)⟩
    (hs (i := 0) ht).congr (he.mono fun he => by
      change pRay p.g 0 e (seam 0) = e
      rw [seam_zero, he.1.at_zero])
  have ha : Ev (e.1 ∈ annulus) := he.mono fun he => d.k_annulus (interior_subset he.1.here)
  have hh : Ev (d.crease = true → p.r = -3 → Hand d.P p.g e.1 d.x) := by
    refine ev_imp.mpr fun hc => ev_imp.mpr fun hm => ?_
    have hc := ev_const.mp hc
    have hr := p.near.of_within.eq_of_const hm
    have hv := p.vertical fun u => (p.course u).vertical hc hr.le
    obtain ⟨P, hh⟩ := (p.course 0).hand hc hr _ (hl.upper _)
    have ht := hh.transfer (d.sample p.lim_mem _).setup tendsto_const_nhds
      (p.lite.metric.tendstoLocallyUniformlyOn.mono d.h.sub) he₀.fst.tendsto tendsto_const_nhds
    filter_upwards [ht, ha, hv, p.swim.big.ev (eventually_ge_atTop P)] with _ ht ha hv hp
    exact (ht ha hv.mem).extend hv hp
  filter_upwards [he, hb, hh] with _ he hb hh
  have hu := Pin.Up.mk he.1 he.2.le
  exact ⟨_, ⟨hu.within interior_subset, hb⟩, he.2, hu.toTrapped, hh⟩

end Late
end Point

/-! ## Choosing a path to the split endpoint -/

lemma throughout {a b : ℝ} (sub : Icc a b ⊆ path) {f : Hy (ℝ → Prop)}
    (h : ∀ p : d.Point, Ev (p.r ∈ Icc a b) → p.lim ∈ Icc a b → Ev (f p.r)) :
    Ev (∀ r ∈ Icc a b, f r) := by
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  obtain ⟨_, hr', hn⟩ := isCompact_Icc.exists_near hr
  exact h ⟨_, _, hn.within (hr.mono fun h => sub h)⟩ hr hr'

lemma reaching (hd : δ ∈ Ioc 0 1) {f : Hy (ℝ → Prop)}
    (h : ∀ p : d.Point, p.Late → Ev (f p.r)) :
    Ev (∀ r ∈ reach δ, f r) :=
  d.throughout ((reached hd).trans later_path) fun p hr hm =>
    h p ⟨hr.mono fun h => reached hd h, reached hd hm⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]
    [Pin.WrapAPI]

lemma radius :
    ∃ δ ∈ Ioc (0 : ℝ) 1, Ev (∀ r ∈ Icc (-δ) δ,
      EGood (d.g r) d.P rim stop d.crease d.J d.K d.locus) := by
  have h (r : Hy ℝ) (hr : Near (𝓝 0) r) :
      Ev (EGood (d.g r) d.P rim stop d.crease d.J d.K d.locus) :=
    Point.good (p := ⟨r, 0, hr.within (hr.mem
      (Icc_mem_nhds (by norm_num) (by norm_num)))⟩) rfl
  have he : ∀ᶠ v in uf ×ˢ 𝓝 (0:ℝ),
      EGood ((@g d v.1) v.2) (@P d v.1) rim stop d.crease d.J d.K d.locus :=
    (eventually_prod_near (fun r => EGood (d.g r) d.P rim stop d.crease d.J d.K d.locus)).mpr h
  obtain ⟨_, hs, t, ht, hh⟩ := mem_prod_iff.mp he
  obtain ⟨δ, hd, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hb
  have hi : Icc (-(min δ 1)) (min δ 1) ⊆ t :=
    (Icc_subset_Icc (neg_le_neg (min_le_left ..)) (min_le_left ..)).trans hb
  exact ⟨_, ⟨lt_min hd zero_lt_one, min_le_right ..⟩,
    mem_of_superset hs (fun i hi' r hr => hh (a := (i,r)) ⟨hi', hi hr⟩)⟩

/-- Choose radius by underspill for the crossing regime. Choose the separation tolerance
for designated roots by a second underspill, relative to that fixed radius. -/
lemma cycle_crossing [BeaconAPI] :
    ∃ δ ∈ Ioc (0 : ℝ) 1, Ev (Crosses d.crease d.J d.K d.locus d.x d.P d.g δ) := by
  obtain ⟨δ, hd, good⟩ := d.radius
  obtain ⟨ρ, hr, unique⟩ := Pin.Tracking.underspill
    (fun ρ => ∀ r ∈ reach δ, ∀ e f, d.Tag d.P ρ r (d.g r) e → d.Tag d.P ρ r (d.g r) f → e = f)
    (fun _ ht => d.reaching hd fun _ hl =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
        ev_imp.mpr fun he => ev_imp.mpr fun hf => hl.unique ht he hf)
  have link : Ev (∀ r ∈ reach δ, ∃ e, d.Link d.P ρ r (d.g r) e) :=
    d.reaching hd fun _ hl => hl.link hr
  have setup : Ev (∀ r ∈ path, EdgeSetup (d.g r) d.P rim stop d.J) :=
    d.all_points _ fun p => p.setup
  have hd' : δ ∈ path := ⟨le_trans (by norm_num) hd.1.le, hd.2⟩
  have clear : Ev (Pin.Clear (d.g δ) d.P d.K) :=
    (Point.clear (p := ⟨_, _, (Near.const _).within (ev_const.mpr hd')⟩) hd.1)
  have pilot : Ev (d.crease = true → ∀ r ∈ Icc (-4) (-3), Pilot d.P (d.g r) d.x) :=
    ev_imp.mpr fun hc => d.throughout (Icc_subset_Icc le_rfl (by norm_num))
      fun p _ hm => p.pilot (ev_const.mp hc) hm.2
  have strict : Ev (d.crease = false → ∀ r ∈ Icc (-4) (-δ), StrictEdge (d.g r) rim stop d.J) :=
    ev_imp.mpr fun hc => d.throughout
      (Icc_subset_Icc le_rfl ((neg_nonpos.mpr hd.1.le).trans zero_le_one))
      fun p _ hm => p.strict (ev_const.mp hc) (hm.2.trans_lt (neg_lt_zero.mpr hd.1))
  refine ⟨_, hd, ?_⟩
  filter_upwards [setup, d.h.cont, d.collar, good, clear, strict, pilot, link, unique]
    with _ hs ht hv hg hc he hp hl hu
  exact Lot.crosses ⟨hd, hs, ht, hv, hg, hc, he, hp, hl, hu⟩

theorem dive_api [BeaconAPI] : DiveAPI where
  crosses h := cycle_crossing ⟨_, _, _, _, _, _, _, _, _, h⟩

end Diving

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Tuning.Diving.dive_api

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning

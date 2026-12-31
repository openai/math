module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Sphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.GeometryCornerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest.TwinTransfer

/-!
# Realizing the raw crossing

Last assembly for Xe and Ae.

* Package a stationary cycle family as an album, retaining with it
  plans for the effective outer caps at its anchor.
* Realization with statistical oscillations at that family. The anchor
  has quiet caps for the realized metric too, ready for use later.
* Slow cycling of the realized family to get a vacuum path. The
  geometric conditions at the effective level suffice: we previously
  proved a playback theorem for exactly the type of approximation we get
  here.
* Also retain paths varying through the stationary family (no slow
  cycle), as a reserve. In the creased case this gives the twin
  excursion for the knob argument (VI §21).
* Keep the timing of regularities throughout; in particular there is
  no circularity with the choice of the two angular-rate parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Cal DeckStat Stat Render Ultra Cyl World Geometry Set Filter Bichar Attach
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

/-! ## Packing an album

We keep the original parameter box type: only a compact subset is used.
The seed family is jointly differentiable *near* each selected parameter,
so in particular meets the Lipschitz hypothesis at lower orders.
-/

def Cycles.album (c : Cycles) : Album :=
  ⟨cut 0.206, 1, c.K, c.seed, c.start⟩

namespace Cycles.Valid

variable {c : Cycles} {b : Bool} {n k J a S : ℕ} (v : c.Valid b k J a S)
include v

lemma album_good (hn : n+1 ≤ k) : c.album.Good n where
  compact := v.compact
  anchor := v.mem ..
  reg _ hx :=
    let ⟨_, h⟩ := (v.fine _ hx).sound
    h.reg
  gentle _ hx := (v.gentle_of_mem hx).of_le (by omega)
  mem _ hx := ((v.fine _ hx).smooth.of_le (by omega)).mem_gas _
  lip := by
    obtain ⟨C, hp, hC⟩ := SeedAt.lip one_ne_zero v.compact fun _ hx =>
      (v.fine _ hx).smooth.of_le hn
    refine ⟨C, hp, fun x hx y hy => ?_⟩
    obtain ⟨h, h'⟩ := hC x hx y hy
    rw [dist_eq_norm]
    exact ⟨h, (by intro e; cases e), h'⟩

lemma album_glow (x) (hx : x ∈ c.album.K) :
    IsCSS (c.album.g x) ∧
    ∀ z ∈ ofI '' {u | rad (sp u) ∈ Icc 0.098 0.2035},
      Coord.ricci (met (c.album.g x)) z ≠ 0 := by
  refine ⟨(v.fine _ hx).smooth.fst.css, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, h⟩ := (v.fine x hx).sound
  exact h.gleams z hz

end Cycles.Valid

/-! ## Realization and playback with caps in reserve

We keep the prescribed effective caps and a draw at the starting
point. The witnessed anchor metric is **unchanged** by rowing.
Its door can then be obtained by geometric transfer (`Corner`).
-/

set_option genSizeOf false

public structure Covers (L : ℕ) (g : Hy Fabric) (y : Seed) where
  P : Plan
  ready : P.Ready 60 (region (cut 0.206)) (met y.1) (Gas.phys (Gas.light y.1 (y.2 ^ 2)))
  plate (t x) : rad x = 1 → (horizon y.1).r t x = rad (ofDisk (P.a • x))
  U : Set (V 4)
  collar : P.Collar U

  M : Hy ℝ
  big : Near atTop M
  s : Hy Kernel.Scale
  d : Hy Draw
  draw : Ev (s.Good CornerAPI.order ∧ M < s.K ∧ d.Valid L P U (met g) M s)

  vac : Ev (Vac (cut 0.206) g)

def Recorded (L : ℕ) (c : Cycles) : Prop :=
  ∃ (p : Hy ℕ) (g : Hy (ℝ → Fabric)), Playback L p g c ∧
    (∃ w : Hy (Stat.Par → Fabric), Reserve c.album L p w ∧ Ev (g (-4) = w c.start)) ∧
    Nonempty (Covers L (g (-4)) (c.seed c.start))

lemma exists_large : ∃ M : Hy ℝ, Near atTop M :=
  have h : Near atTop UIdx.index := near_atTop.mpr ev_index
  ⟨fun [UIdx] => (UIdx.index : ℝ), tendsto_natCast_atTop_atTop.comp h.tendsto⟩

public lemma tape_of_gauge {L p : ℕ} {g : ℝ → Fabric}
    (h : ∀ t, Render.Reg (cut 0.202) p (g t) ∧ Wards (g t) ∧
      (cdGauge L).mem (g t) ∧ (cdGauge L).Tendsto g (𝓝 t) (g t)) :
    Tape L p g := by
  have hc t : IsCd L (g t) :=
    let ⟨_, hm⟩ := (h t).2.2.1
    hm.isCd
  exact ⟨fun t => (h t).1, fun t => (h t).2.1, hc,
    fun t => of_cdGauge_tendsto (hc t) (h t).2.2.2⟩

/-- Fix the playback order in advance. This tells us how high to
realize, hence how high to ask for cycle regularity. This is all
prior to pace requests (α small enough then S large enough). -/
lemma record [End] [RowingAPI] (L : ℕ) (hl : 60 ≤ L) :
    ∃ k ≥ L, ∀ {b J a S} (c : Cycles), c.Valid b k J a S → Recorded L c := by
  obtain ⟨l, hL, row⟩ := RowingAPI.row L
  let m := max CornerAPI.order Kernel.order
  obtain ⟨n₀, realize⟩ := End.realize l m
  let n := max n₀ l
  have h₀ : n₀ ≤ n := le_max_left ..
  have hl' : l ≤ n := le_max_right ..
  refine ⟨n+1, by omega, ?_⟩

  -- Obtain deck width from the album; now fix a plan.
  intro b J a S c v
  have good := v.album_good (le_refl (n+1))
  obtain ⟨B, hb⟩ := realize n h₀ _ good
  obtain ⟨_, ⟨P, ready, eq, plate⟩, large⟩ :=
    ((v.anchor.caps _ subset_rfl).and (eventually_ge_atTop B)).exists
  obtain ⟨U, collar, hu⟩ := hb P (ready.of_le (Nat.le_succ n)) (eq.symm ▸ large)

  -- Unbounded realization accuracy.
  obtain ⟨M, big⟩ := exists_large
  obtain ⟨w, hw⟩ := ev_exists.mp ((near_atTop.mp big 2).mono fun h => hu _ h)
  obtain ⟨good', hd⟩ := ev_and.mp hw
  obtain ⟨s, hd⟩ := ev_exists.mp hd
  obtain ⟨d, hd⟩ := ev_exists.mp hd

  -- Row; the anchor stays fixed giving covers in reserve.
  obtain ⟨p, g, family, reserve, rides⟩ :=
    row n hl' _ good rfl v.album_glow _ v.continuous v.mem v.periodic v.even v.const
      M w big (good'.mono fun h => h.of_le le_rfl (le_max_right ..))
  refine ⟨p, g, ⟨family.mono (fun h => tape_of_gauge h.2.2), rides⟩,
    ⟨w.h, reserve, family.mono fun h => h.2.1⟩,
    ⟨P, ready.of_le (by omega), plate, U, collar, M, big, s, d, ?_, ?_⟩⟩
  · filter_upwards [family, hd] with i f h
    rw [f.2.1]
    exact ⟨h.1.mono (le_max_left ..), h.2.1, h.2.2.of_le hL⟩
  · filter_upwards [family, good'] with i f h
    rw [f.2.1]
    exact h.vac good.anchor

/-! ## Door

Use the corner continuation (Rg3), thanks to tracking at the
anchor. This is why we retained the draw at higher accuracy and
sufficient order. We get attachment with the section of the
*actual* horizon. Thus the eventual attachment argument can
use this specific anchorage.
-/

public lemma Covers.preserved [EAlg.GeometryAPI] [CornerAPI]
    {z : Zone} {k L : ℕ} {y : Seed} {g : Hy Fabric}
    (c : Covers L g y) (hl : 60 ≤ L) (hw : z.θ.W + 1 ≤ L)
    (valid : z.θ.Valid) (a : AnchorModel k z.θ.G y)
    (h : AnchorShadow z.θ.G g y.1)
    (reg : Ev (Good g ∧ IsCd L g ∧ Wards g)) :
    Ev (Anchored z ⟨g, center⟩) := by
  have lo : 3 ≤ z.θ.W ∧ z.θ.W + 1 ≤ z.θ.G := by upar at valid.tower
  obtain ⟨corr, weak, tracks⟩ := h.track
  have bigK : Near atTop c.s.K := tendsto_atTop_mono' uf
    (c.draw.mono fun d => d.2.1.le) c.big.tendsto
  have forty : (40 : ℕ∞ω) ≤ L := by exact_mod_cast (by omega : 40 ≤ L)
  let cliff : Corner := {
    k := z.θ.W
    low := lo.1

    g₀ := y.1
    b := _
    zone := _
    P := _
    ready := c.ready
    U := _
    collar := c.collar
    H₀ := horizon y.1
    valid₀ := a.strict.toValid
    shell₀ := a.band'
    plate := c.plate _

    g := g
    good := reg.mono fun r => r.1
    cd := reg.mono fun r _ hx => contDiffAt_met ((r.2.1.of_le forty).contDiffAt hx)
    vac := by
      filter_upwards [reg, c.vac] with i r v x _ hx
      exact v.ricci r.1 ((r.2.1.of_le forty).of_le (by decide)) hx
    lite := h.lite

    H := horizon g
    valid := h.strict.mono fun e => e.toValid
    shell := h.band
    reg := h.strict.mono fun e => e.high.of_le (by exact_mod_cast lo.2)
    region := _
    inside := a.inside
    c := corr
    weak := weak
    tracks := tracks

    d := c.d
    M := _
    s := c.s
    bigM := c.big
    bigK := bigK
    draw := c.draw.mono fun d => d.2.2.of_le (max_le hw hl) }
  have pass := cliff.front (c.draw.mono fun d => d.1)
  filter_upwards [pass, h.strict, h.clear, reg] with i hp edge clear r
  obtain ⟨f, front, section_eq⟩ := hp
  exact ⟨f, front, edge, fun x _ => congrFun section_eq x, fun _ => clear, r.2.2⟩

/-! ## Excursions in reserve

The second use of geometric transfer. All members in reserve
yield the floor conditions, by the same argument as playback.
For the twin excursions the pilot can actually be transferred
by C⁰ geometry alone, simply keeping a vertical line timelike,
as also used in `Geometry.Edge.Dive`. We do this even as the
excursion dial varies, keeping the marks of *limiting* excursions;
the metric paths agree with the continuously varying family
regardless of marks.
-/

section Reserve
open SmoothBranching.Extensions Ultra.Extensions

lemma Ride.pilot [ChangeAPI] [Lor.PathTheory]
    {L : ℕ} {p : Hy ℕ} {g gb : Hy Fabric} {corr : Hy Corr} {seed : Fabric}
    (h : Ride L p g gb corr (fun _ => seed)) (hn : 2 ≤ L)
    {x : V 3} {y : Hy (V 3)} (hv : Vertical (ge seed) x)
    (near : Near (𝓝 x) y) (mem : Ev (y ∈ World.annulus)) :
    Ev (Pilot (Cyl.shift p) (ge g) y) := by
  have swim := h.swim_e hn
  have time : Ev (∀ t, (Lor.ofSlice (ge g)).time (tx t y) (tx 1 0)) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨_, tick⟩ := exists_tick (Cyl.shift p) t
    have hz : tx 0 x ∈ areaE := sub_areaE (by
      change sp (tx 0 x) ∈ World.annulus; simpa only [sp_tx] using hv.mem)
    have pt : Near (𝓝 (tx 0 x)) (tx 0 y) :=
      ((Near.const _).prodMk near).map_nhds (txCLE 3).continuous.continuousAt
    have metric := ((swim.plus tick).metric _ hz).near pt
    simp only [Bichar.shift, ← tx_add, zero_add, add_zero] at metric
    have hh := hv.time 0
    exact ((metric.tendsto.bil tendsto_const_nhds tendsto_const_nhds).eventually
      (gt_mem_nhds hh.1)).mono fun _ h => ⟨h, hh.2⟩
  filter_upwards [swim.pos, mem, time] with i hp hm ht
  exact Vertical.pilot ⟨hm, ht⟩ hp

variable [ChangeAPI] [TubeAPI] [Signal.FlashAPI] [Damping.CycleAPI]
    {L k : ℕ} {p : Hy ℕ} {w : Hy (Stat.Par → Fabric)} {θ : Turf} {b : Bool} {c : Cycles}
    (h : Reserve c.album L p w) (v : c.Valid b k θ.G θ.a θ.S)
    (hl : 3 ≤ L) (hk : L ≤ k) (hn : 101 * θ.M ≤ L)
include h v hl hk hn

lemma Reserve.floor :
    Ev (∀ a ∈ c.K, Cal.Floor (c.hall.zone b θ) p (w a)) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun mem => ?_
  obtain ⟨a, ha, near⟩ := v.compact.exists_near mem
  obtain ⟨_, _, ride⟩ := h.rides a u ha mem near
  have walk := v.walkable hl hk (fun _ => ha) ride
  filter_upwards [h.family, mem, walk] with i family hm hw
  obtain ⟨reg, wards, cd, -⟩ := family u hm
  -- Regard any station as a constant tape.
  have tape : Tape L p (fun _ => w u) :=
    ⟨fun _ => reg, fun _ => wards, fun _ => cd,
     fun _ _ hx => (cd.contDiffAt hx).tendsCAt⟩
  exact tape.floor hn (r := 0) hw

lemma Reserve.twin [Lor.PathTheory] :
    Ev (TwinReach (c.hall.zone b θ) ⟨w c.start, center⟩ p) := by
  by_cases hb : b = true
  swap
  · exact .of_forall fun hb' => (hb hb').elim
  obtain ⟨D, hd, F, cont, start, range, test, marks⟩ := v.twin hb
  have guides : Ev (∀ d : unitInterval, ∃ y : unitInterval → V 3,
      Continuous y ∧ y 0 = center ∧ TwinTest (ge (w (F (d, 1)))) d D ∧
      ∀ t, Pilot (Cyl.shift p) (ge (w (F (d, t)))) (y t)) := by
    refine ev_forall.mpr fun d => ?_
    obtain ⟨e, ne⟩ := exists_near_of_compactSpace d
    obtain ⟨y, cy, hy0, hy⟩ := marks e
    have ride (s : unitInterval) {t : Hy unitInterval} (ns : Near (𝓝 s) t) :=
      h.rides _ (F (d, t)) (range (e, s)) (.of_forall (range _))
        ((ne.prodMk ns).map_nhds cont.continuousAt)
    have test' : Ev (TwinTest (ge (w (F (d, 1)))) d D) := by
      obtain ⟨_, _, r⟩ := ride 1 (Near.const _)
      refine (test e).stable (v.equipped_of_mem (range _)).e ?_
        ((r.equipped hl).mono fun he => he.e) ne
      obtain ⟨_, tick⟩ := exists_tick (Cyl.shift p) 0
      have lim := ((r.swim_e (by omega)).plus tick).metric.tendstoLocallyUniformlyOn
      simp only [Bichar.shift_zero] at lim
      exact lim.mono sub_areaE
    have pilot : Ev (∀ t, Pilot (Cyl.shift p) (ge (w (F (d, t)))) (y t)) := by
      refine ev_forall.mpr fun t => ?_
      obtain ⟨s, ns⟩ := exists_near_of_compactSpace t
      obtain ⟨_, _, r⟩ := ride s ns
      exact r.pilot (by omega) (hy s) (ns.map_nhds cy.continuousAt) (.of_forall (hy t).mem)
    exact (test'.and pilot).mono fun h => ⟨y, cy, hy0, h⟩

  filter_upwards [guides, h.floor v hl hk hn, h.family] with i guides floor family _
  choose y cy base test' pilot using guides
  have hn' : θ.M ≤ L := by omega
  have he : (c.hall.zone b θ).crease ≠ false := by change b ≠ false; simp [hb]
  refine ⟨D, hd, fun d t => ⟨w (F (d, t)), y d t⟩, fun d => ?_, fun d t =>
    ⟨floor _ (range _), fun eq => (he eq).elim, fun _ => pilot d t⟩, ?_, cy, test'⟩
  · simp only [start, base]
  · intro u x hx
    have tc : Tendsto F (𝓝 u) (𝓝[c.K] (F u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cont.tendsto _, .of_forall range⟩
    exact (((family _ (range u)).2.2.2 x hx).reindex tc).of_le (Nat.cast_le.mpr hn')

end Reserve

/-! ## Extraction

The regularity orders `N`, `G` are fixed first as allowed by
`Sphere.Timing`. Choose cycle order `k` so that we also have a
recording, including playback at a slightly higher order `L`
than both `N` and `G`. Playback geometry with path access gives
the required raw crossing; besides, we got the door for its
anchor. These properties hold for unbounded accuracy; thus
there is an ordinary such crossing with its anchorage.
-/

variable [SiteCore] [SiteBridge] [HeaderIntro] [Lor.PathTheory]
  [ChangeAPI] [TubeAPI] [Signal.FlashAPI]
  [Damping.CycleAPI] [Damping.TransferAPI]
  [Sector.API] [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI]
  [Tuning.DiveAPI] [EdgeFacts] [EdgeTransfer] [ClearanceAPI]
  [EAlg.GeometryAPI] [CornerAPI]

lemma Recorded.raw {L k N : ℕ} {θ : Turf} {b : Bool} {c : Cycles}
    (h : Recorded L c) (hk : L ≤ k) (hl : 60 ≤ L) (hn : N + 5 ≤ L)
    (ha : Ahead N θ.G θ) (hG : θ.G ≤ N)
    (v : c.Valid b k θ.G θ.a θ.S) :
    ∃ φ : Farm, φ.θ = θ ∧ φ.crease = b ∧ φ.pinned = true ∧
      Crossing N φ ∧ Anchored φ.zone φ.anchor := by
  have hG' : θ.G + 5 ≤ L := by omega
  have hw : θ.W + 1 ≤ L := by have := ha.W; omega
  have farm (g) : (c.hall.farm b θ g).Valid :=
    Farm.of_proper (v.hall.proper ha.valid) v.hall
  obtain ⟨p, g, play, ⟨w, reserve, eq⟩, ⟨cover⟩⟩ := h
  have twin := reserve.twin v (by omega) hk (ha.enough.trans (by omega))
  have path := play.crossing v hG' (by omega) (by omega) ha.enough farm Dwells.of_reg
  have anchor := cover.preserved (z := c.hall.zone b θ) hl hw ha.valid
    v.anchor (play.anchor v hG')
    (play.tape.mono fun tape => ⟨(tape.base _).good, tape.cd _, tape.wards _⟩)
  obtain ⟨i, ⟨cross, anchored⟩, tw, he⟩ := ((path.and anchor).and (twin.and eq)).exists
  rw [← he] at tw
  exact ⟨c.hall.farm b θ (g (-4)), rfl, rfl, rfl, cross tw, anchored⟩

public theorem makeRawAPI [CyclesAPI] [End] [RowingAPI] : RawAPI where
  raw b N G hl hG := by
    let L := N + 60
    have hi : 60 ≤ L := by omega
    obtain ⟨k, hk, h⟩ := record L hi
    filter_upwards [CyclesAPI.exists_cycles b k G hl (by omega)] with a ha
    filter_upwards [ha] with S hs θ ahead ea eS
    cases ahead.graph
    cases ea
    cases eS
    obtain ⟨c, v⟩ := hs
    exact (h c v).raw hk hi (by omega) ahead hG v

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeRawAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

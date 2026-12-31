module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationWiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.KeyAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Acoustic

open scoped Names

open_stabilization_methods

/-!
# Continuation for the calibration rank

## Guide: playlist and manuscript

The modules `Rank.Reverb` furnish rank facts for
the calibration. Most directly this is Hf5.1 (play rank and “Finite
controls and openness”); see also Hc7.1, Xm1.2 for the role of these
tests in tuning and station preparation. We use allocator rank
throughout, even for the variant with pin; so in this respect the
system is as in Hf rather than Xm. The finiteness we need here is
continuation with corrections from a fixed finite-dimensional page
family, and a **compact** family of page controls for the twisted
test.

Background definitions in `Stab.Playable`, `Stab.Desk.Latch`.
The name `Decking` marks an exact tuned station in the calibration;
`Latch` adds controls and play rank. `Playable` is precisely a rank
condition with three clauses as in Hf: shrinking playback over the
circle, real periodic **joint** rank, complex twisted allocator
rank. An individual periodic solution with controls in the joint test
is a `Hit`; a twisted solution with controls is called `Sustained`.

* `ActAPI`: Decking (plus Keyed) gives `Poised`, i.e. we can work as follows in
  testing rank. A shrinking-chamber play over a built page gets
  high regularity (`Seam.Upper`) and solves the Jacobi equation
  (`Seam.Law`). Given a schedule variation (δξ) compatible with
  the twist, expand uniquely to the paired chambers (`Ha.Extension`).
  This gives real and complex linear closure of play and rank readings.
  Consequence e.g. `Joint.sweeps_one`: on a poised deck, joint rank
  directly implies the allocator test at twist one, by complexifying.
* `OcclusionAPI`: play rank persists (`persists`) under appropriate
  small moves between exact decks satisfying given hypotheses.
  Also we obtain a compact atlas (`atlas`) for twisted rank at
  a given deck, i.e. a compact family of primitive pages and uniform
  solution bounds to hit bounded targets at any unit twist.

Proof organization:

* In `Occlusion`, the abstract linear argument around `Poised`;
  then the spanning argument. We reduce persistence and atlas
  to a **single column** continuation argument `Reverb`: given a
  solution on one station, can you continue to the other station
  (or the same station) at a nearby twist, with estimates as needed
  for compactness and convergence of readings? These imply rank
  statements as usual by finite-dimensional openness, i.e. hit
  bounded targets with bounded combinations of continuing the solutions
  for a basis. Uniformize by compactness of the circle. Continuity
  and compactness arguments use the nonstandard method of `Ultra`.
* Here in `Reverb` we assemble the inputs from geometry and playback.
  Continue in the shrinking chamber via the circle control theory
  (`Seam.Upper`); then in expanding, readjusting schedule by tiling.
  Crucially, to use `Ha.Extension` (`tangent_near`) we don't need
  **small differences** globally! Pointwise convergence with
  uniform bounds suffices. This is one reason it works for us to
  express the extension theory over trajectories on the line, not
  about individual twists. Again we only get pointwise convergence
  to start, but uniform high bounds, thus convergence locally with
  ample derivatives (`MR.IsoAPI`), thus convergence of the readings.
  We don't need a separate subtraction argument at varying twists.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.Stab.MR SmoothBranching.Stab.MR Run
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast Topology ENat

local notation "G" => Ground (Ten ℝ)

variable {θ : Turf}

/-! ## The data we use at a tuned station -/

local notation "topLev" => θ.S * 97 / 100
local notation "low" => θ.xt / 20

def extPair (s : Console θ) : Extension.Pair := ⟨⟨s.east, s.xi, s.u⟩, s.v⟩

theorem iso_le {i j} {u : G} (hu : (Ground.Iso j univ).mem u) (h : i ≤ j) :
    (Ground.Iso i univ).mem u :=
  let ⟨_, hu⟩ := hu; ⟨_, Ground.Iso_of_le hu h⟩

variable [Cusp.Engine] [Tracks] {s : Console θ}

/-- Independent of calibration geometry: the properties of a deck needed
for paired continuation. -/
structure Sound (s : Console θ) : Prop where
  on : s.On
  ready : s.Ready
  off : s.k = 0
  joinCh : s.Union ⊤ θ.pitch
  guard : Guard θ s.east s.xi s.cap s.v s.P
  arms : ∃ U, Arms U s.toRun s.cmd
  period : s.cmd.job.P = s.P
  depth : MR.depth s.cmd + 2 ≤ low

namespace Sound

variable (h : Sound s)
include h

theorem low_ge : 100 ≤ low :=
  le_trans (le_trans (depth_ge _) (Nat.le_add_right _ _)) h.depth

theorem pitch : topLev ≤ θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash
  upar at h.on.valid.tower

theorem toLow : low ≤ topLev - 1000 := by
  unfold Turf.xt
  upar at h.on.valid.tower

theorem top : low ≤ topLev :=
  h.toLow.trans (Nat.sub_le ..)

theorem depth_hi : MR.depth s.cmd + 2 ≤ θ.pitch :=
  h.depth.trans (h.top.trans h.pitch)

/-! ## Extension inputs -/

theorem range : Extension.Range θ topLev := by
  constructor <;> upar at h.on.valid.tower

theorem u : (Ground.Iso topLev univ).mem s.u :=
  iso_le h.on.sound (by unfold Turf.sound; upar at h.on.valid.tower)

theorem v : (Ground.Iso topLev univ).mem s.v :=
  iso_le h.joinCh.iso h.pitch

theorem u' : (Ground.Iso 100 univ).mem s.u :=
  iso_le h.u (h.low_ge.trans h.top)

theorem v' : (Ground.Iso 100 univ).mem s.v :=
  iso_le h.v (h.low_ge.trans h.top)

theorem studio {k} : StudioE s.east s.xi s.cap s.v k s.P :=
  { h.joinCh.studio with setup := h.joinCh.studio.setup.of_le le_top }

theorem cipher : Cipher s.setup s.east 100 s.P :=
  { h.joinCh.cipher with
    west := h.joinCh.cipher.west.of_le le_top
    east := h.joinCh.cipher.east.of_le le_top }

theorem rim : Extension.ZeroRim (s.setup.shrink.F s.u) := by
  intro t x hx
  have k := h.on.eqn t (show x ∈ ki from hx.2)
  rwa [Take.F, h.on.shrink, h.off, He.Damp.op_off, add_zero] at k

theorem base [Extension.Coupling] :
    Extension.Base θ s.cap s.P topLev (extPair s) where
  safe := ⟨h.studio, h.guard, h.v, h.joinCh.per, h.joinCh.period⟩
  transfer := Extension.Coupling.transfer h.studio h.u' h.v' h.joinCh.pairing
  canon := h.joinCh.canon
  iso := h.u
  periodic := h.on.periodic.u

/-! ## Regularity and equations in I -/

section

variable [LawAPI]

theorem west {g : Song θ} (hs : s.Flows g) (hf : g.force = 0)
    (hb : (Body.volume θ univ).mem g.body) :
    s.Westward g.u := by
  have ht := hs.tune h.on.toBasic
  obtain ⟨_, hb⟩ := hb
  refine ⟨⟨_, hb.1⟩, ht.per, fun t => (ht.fits t trivial).1.1, fun t x hx => ?_⟩
  have k := ht.eqn t trivial hx
  change s.dF g.u t x = _ at k
  rwa [Take.dF, h.on.shrink, h.off, He.Damp.op_off, add_zero, hf] at k

variable [StateAPI]

theorem loop {p g} (hp : Page.Built θ p) (hg : s.Loop p g) : s.Westward g.u :=
  h.west hg.2.2.1 (by rw [Song.force, hg.1]; rfl) (hg.volume h.ready hp.wrap)

theorem wind {z p g} (hz : ‖z‖ = 1) (hp : ∀ w, Page.Built θ (p w))
    (hg : s.Wind z p g) (w) : s.Westward (g w).u := by
  refine h.west (hg.2.2 w).1 ?_ (hg.volume_at h.ready hz (fun w => (hp w).wrap) w)
  exact congrArg (fun d => Drive.force (d w)) hg.1

end

/-! ## Unique continuation to E -/

omit h [Cusp.Engine] [Tracks] in
theorem mem_gauge {du ξ} (hu : s.Westward du) (hx : slotsGauge.mem ξ) :
    (Extension.gauge topLev).mem (du, ξ) :=
  let ⟨_, hu⟩ := hu.smooth
  let ⟨_, hx⟩ := hx
  ⟨_, Ground.Iso_valid.mono hu (le_max_left ..), slotsGauge_valid.mono hx (le_max_right ..)⟩

variable [Extension.Coupling] [Extension.API]

theorem response {du dv ξ} (hu : s.Westward du) (hx : slotsGauge.mem ξ) :
    s.Eastward du dv ξ ↔ dv = s.nextE (du, ξ) := by
  have hu' := iso_le hu.smooth (h.low_ge.trans h.top)
  constructor
  · intro hv
    have hv' := iso_le hv.smooth h.low_ge
    exact (Extension.API.tangent_unique h.range h.base (mem_gauge hu hx) ⟨
      Extension.Coupling.tangent h.studio h.u' h.v' hu' hv' h.joinCh.pairing hv.variation,
      hv.canon, hv.per, hv'⟩).symm
  · intro he
    obtain ⟨hr, hv⟩ := Extension.API.response h.range h.base (mem_gauge hu hx)
    change dv = Extension.tangent s.cap (extPair s) (du, ξ) at he
    rw [← he] at hr hv
    exact ⟨iso_le hv h.toLow, hr.per, hr.canon,
      Extension.Coupling.variation h.cipher h.studio h.u' h.v' h.on.periodic.u h.joinCh.period
        h.on.studio.good hu' hr.iso h.joinCh.pairing h.rim hr.solves
        (fun t x hx => hu.solves t x hx.2)⟩

variable [LawAPI] [StateAPI] [MeterAPI] [IsoAPI]

theorem poised : s.Poised s.cmd where
  east := h.joinCh.studio.setup.periodic
  timed :=
    let ⟨_, _, ht⟩ := h.joinCh.studio.setup.timed; ⟨_, ht⟩
  period := h.period
  arms := h.arms
  meter hu hv hp :=
    let ⟨_, ha⟩ := h.arms; doutputsMap_apply ha hu hv hp
  west_clean hu := IsoAPI.clean (h.depth.trans h.top) hu.smooth
  east_clean hv := IsoAPI.clean h.depth hv.smooth
  loop := h.loop
  wind := h.wind
  response := h.response
  shift hu hx t := congrFun (Extension.API.tangent_shift h.range h.base (mem_gauge hu hx)) t
  loop_zero := Take.Loop.zero
  loop_add := Take.Loop.add
  loop_smul := Take.Loop.smul
  wind_zero := Take.Wind.zero
  wind_add := Take.Wind.add
  wind_smul := Take.Wind.csmul
  single := Take.Loop.single
  probe := Take.Wind.loop

end Sound

/-! ## Between stations -/

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

structure Nearby (s : Console θ) (t : Hy (Console θ)) : Prop where
  pre : Sound s
  post : Ev (Sound t)
  limit : s.Limit t.toTake
  follows : Following s.toRun s.cmd t.toRun t.cmd
  cap : Ev (t.cap = s.cap)
  keys : Ev (s.east.Keys t.east)
  wires : t.east.wires - s.east.wires ≺₀g[Setup.iso topLev] 1
  xi : t.xi - s.xi ≺₀g[slotsGauge] 1
  u : t.u - s.u ≺₀g[Ground.Iso topLev univ] 1
  v : t.v - s.v ≺₀g[Ground.Iso topLev univ] 1

namespace Nearby

omit [Cusp.Engine] [Tracks] in
theorem diff_refl {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    (x : E) : x - x ≺₀g[p] 1 := by
  simp only [sub_self]
  exact EvValid.zero (.of_forall hp)

theorem refl [StateAPI] (h : Sound s) : Nearby s s where
  pre := h
  post := .of_forall h
  limit := h.ready.limit
  follows := let ⟨_, ha⟩ := h.arms; ha.following
  cap := .of_forall rfl
  keys := .of_forall ⟨rfl, rfl, rfl, rfl⟩
  wires := diff_refl (Gauge.pi_valid fun _ => Ground.Iso_valid) _
  xi := diff_refl slotsGauge_valid _
  u := diff_refl Ground.Iso_valid _
  v := diff_refl Ground.Iso_valid _

variable {t : Hy (Console θ)}

theorem of_close [WiringAPI] (h : Sound s) (ht : Ev (Sound t)) (hl : s.Limit t.toTake)
    (hc : s.Close t) (ha : Ev t.OnAir) : Nearby s t where
  pre := h
  post := ht
  limit := hl
  follows := hc.following h.on h.joinCh h.period h.depth_hi ha
  cap := hc.cap
  keys := hc.east.keys
  wires := hc.east.wires.map (.of_forall fun _ hw =>
    ⟨hw.1, fun i => Ground.Iso_of_le (hw.2 i) (by omega)⟩)
  xi := hc.xi
  u := hc.near.image.map (.of_forall fun _ hw =>
    Ground.Iso_of_le hw.1 (by upar at h.on.valid.tower))
  v := hc.v.map (.of_forall fun _ hw => Ground.Iso_of_le hw h.pitch)

variable (h : Nearby s t)
include h

theorem close_pair [Extension.Coupling] :
    Extension.ClosePair s.cap s.P topLev (extPair s) (extPair t) := by
  have hb : Ev (Extension.Base θ s.cap s.P topLev (extPair t)) := by
    filter_upwards [h.post, h.cap, h.follows.P] with _ ht hp he
    rw [← hp, ← he]
    exact ht.base
  exact {
    input := ⟨h.keys, hb.mono (fun b => b.safe.studio.setup), hb.mono (fun b => b.safe.studio.valid),
      hb.mono (fun b => b.periodic), h.wires, h.xi, h.u⟩
    matchEv := hb.mono (fun b => ⟨b.transfer, b.safe.per, b.canon⟩)
    v := h.v
  }

/-! ## Following the extended solution -/

/-- Extension at nearby stations sends pointwise converging data with high
uniform bounds to pointwise converging responses, also uniformly bounded
with some loss. Upgrade to convergence with enough derivatives for
the meter readings. Crucially, we don't need globally small differences:
convergence of schedules is only slot-by-slot when varying the twist! -/
theorem response [IsoAPI] [Extension.Coupling] [Extension.API]
    {u : G} {u' : Hy G} (hu : Approach (depth s.cmd) univ uf @u' u)
    (hu' : u' ≲g[Ground.Iso topLev univ] 1)
    {ξ : Slots ℝ} {ξ' : Hy (Slots ℝ)}
    (hx : Near (𝓝 ξ) ξ') (hx' : ξ' ≲g[slotsGauge] 1) :
    t.nextE (u', ξ') ≲g[Ground.Iso low univ] 1 ∧
    Approach (depth s.cmd) univ uf (fun _ => t.nextE (u', ξ')) (s.nextE (u, ξ)) := by
  have hx0 : (u', ξ') ≲g[Extension.gauge topLev] 1 :=
    (Ground.Iso_valid.evValid.prod_iff slotsGauge_valid.evValid).mpr ⟨hu', hx'⟩
  have hun : Near (𝓝 u) u' := by
    refine tendsto_pi_nhds.mpr (fun r => tendsto_pi_nhds.mpr fun x => ?_)
    simpa using (hu (tx r x) trivial).tendsto_apply tendsto_const_nhds
  have he : Ev (Extension.tangent s.cap (extPair t) (u', ξ') = t.nextE (u', ξ')) := by
    filter_upwards [h.cap] with _ e
    rw [← e]
    rfl
  have hb := (Extension.API.tangent_bound h.pre.range h.pre.base h.close_pair hx0).congr he
  have hn := (Extension.API.tangent_near h.pre.range h.pre.base h.close_pair hx0
    (hun.prodMk_nhds hx)).congr' he
  refine ⟨hb.map (.of_forall (fun _ b => Ground.Iso_of_le b h.pre.toLow)),
    IsoAPI.of_pointwise (h.pre.depth.trans h.pre.toLow) hb ?_⟩
  exact fun _ _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hn _) _

theorem cells : Ev (t.east.cells t.P = s.east.cells s.P) := by
  filter_upwards [h.keys, h.follows.P] with _ hk hp
  rw [hp, hk.cells]

end Nearby

omit [Cusp.Engine] [Tracks] in
theorem bound_of_diff {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : E} {y : Hy E}
    (h : y - x ≺₀g[p] 1) (hx : p.mem x) : y ≲g[p] 1 := by
  simpa only [sub_add_cancel] using hp.evValid.add h.bound (hp.bound_const hx)

/-! ## Continuing a periodic solution -/

namespace Nearby

variable {t : Hy (Console θ)}
variable [StateAPI] [LawAPI] [IsoAPI] [MeterAPI] [Extension.API] [Extension.Coupling]

theorem hit [CircleAPI] (h : Nearby s t) (hc : s.Circle)
    {e g dv} (he : s.Hit s.cmd e g dv) :
    ∃ (p' : Hy Page) (g' : Hy (Song θ)) (dv' : Hy G), Ev (t.Hit t.cmd (p', e.2) g' dv') ∧
      Approach (depth s.cmd) univ uf (fun _ => g'.u) g.u ∧
      Approach (depth s.cmd) univ uf (@dv') dv := by
  obtain ⟨_, _, D, hd⟩ := hc.chart h.pre.ready
  obtain ⟨a, g', hl, -, -, hb⟩ := h.limit.loop_limit
    (fun _ => (hd.built _).wrap) (hd.clears 1 norm_one) he.loop he.tape.wrap
  have hh := h.pre.poised
  have hu : g'.u - g.u ≺₀g[Ground.Iso topLev univ] 1 :=
    hb.map (.of_forall (fun _ hx => hx.1))
  have hu' := bound_of_diff Ground.Iso_valid hu (he.west hh).smooth
  have ha := IsoAPI.small_approach (h.pre.depth.trans h.pre.top) (he.clean_u hh) hu
  have hx := slotsGauge_valid.bound_const (slots_mem hh.east he.valid)
  rw [he.nextE hh]
  refine ⟨e.1 + Take.long θ D a, g', _, ?_, ha,
    (h.response ha hu' tendsto_const_nhds hx).2⟩
  filter_upwards [h.post, hl, h.keys, h.follows.P, h.follows.job, h.follows.device]
    with _ ht hl hk hp hj hd'
  exact ht.poised.mk_hit (he.tape.add (hd.built _))
    (by rw [hp]; exact hk.valid he.valid) (by rw [Cmd.adjust_congr hj hd']; exact he.knobs) hl

end Nearby

/-! ## Continuing a twisted solution -/

section

omit [Cusp.Engine] [Tracks]

theorem cx_bound {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {x : Hy (Cx E)} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b] :
    GBound R p.cx x 1 ↔ ∀ w : ℂ, GBound R p (x w) 1 := by
  constructor
  · rintro ⟨_, hx, hr⟩ w
    refine ⟨_, hx.mono (fun hx => Gauge.cx_apply hx w), ?_⟩
    simpa only [one_mul] using GRel.mul_left hr (b.of_bound (.const ‖w‖))
  · intro h
    obtain ⟨_, hu, hr⟩ := h 1
    obtain ⟨_, hv, hs⟩ := h (-Complex.I)
    refine ⟨_, ?_, GRel.add hr hs⟩
    filter_upwards [hu, hv] with _ hu hv
    rw [← Cx.pair_self x]
    exact hp.cx_pair hu hv

theorem validTwist_keys {e e' : Setup} (hk : e.Keys e') {P z ξ} (h : e.ValidTwist P z ξ) :
    e'.ValidTwist P z ξ where
  shift _ _ := by rw [← hk.reps, h.shift]
  zero _ _ _ := by rw [← hk.na]; exact h.zero _ _ _

theorem twist_slots {e : Setup} {P z ξ}
    (he : e.Periodic P) (hz : z ≠ 0) (h : e.ValidTwist P z ξ)
    (Z : Hy ℂ) (hZ : Ev (‖Z‖ = 1)) (hn : Near (𝓝 z) Z) :
    ∃ ξ' : Hy (Cx (Slots ℝ)), Ev (e.ValidTwist P Z ξ') ∧
      ξ' ≲g[slotsGauge.cx] 1 ∧ ∀ w : ℂ, Near (𝓝 (ξ w)) (ξ' w) := by
  refine ⟨e.tileTwist P Z ξ, hZ.mono (fun hz => Setup.validTwist_tileTwist he.reps_pos
    (norm_ne_zero_iff.mp (hz ▸ one_ne_zero)) _), ?_, fun w => ?_⟩
  · obtain ⟨R, hR⟩ := Setup.exists_tileTwist_bound he.reps_pos ξ
    refine (cx_bound slotsGauge_valid).mpr fun w => ⟨‖w‖ * R, ?_, Budget.base.of_bound (.const _)⟩
    filter_upwards [hZ] with _ hz
    have hn := (norm_nonneg _).trans (hR _ hz w 0 0)
    exact ⟨hn, fun n => ⟨hn, hR _ hz w n⟩⟩
  · simpa only [h.tileTwist_eq hz, Near] using Setup.tendsto_tileTwist
      (s := e) (P := P) (ξ := ξ) hz hn (tendsto_const_nhds (x := w))
      (f := fun _ => ξ) (fun _ => tendsto_const_nhds)

end

namespace Nearby

variable [StateAPI]

omit [Cusp.Engine] in
theorem wind_limit [CircleAPI] {τ : Take θ} {σ : Hy (Take θ)}
    (l : τ.Limit σ) (hc : τ.Circle)
    {z p g} (hz : ‖z‖ = 1) (hp : ∀ w, Page.Built θ (p w)) (hg : τ.Wind z p g) :
    ∃ K, Shelf K ∧ ∀ Z : Hy ℂ, Ev (‖Z‖ = 1) → Near (𝓝 z) Z →
      ∃ (q : Hy (Cx Page)) (g' : Hy (Cx (Song θ))),
        Ev (OnShelf K q) ∧ Ev (σ.Wind Z (Cx.map (Page.long θ).toLinearMap q) g') ∧
        σ.datum g' ≲g[(stGauge θ θ.mid).cx] 1 ∧
        Cx.map Song.body g' ≲g[(Body.volume θ univ).cx] 1 ∧
        ∀ (w : ℂ) (x y : ℝ),
          (g' w).u - (g w).u ≺₀g[Ground.Iso topLev (Icc x y)] 1 := by
  obtain ⟨_, _, D, hd⟩ := hc.chart l.ready
  obtain ⟨K, hk, hq⟩ := shelf_perturb hp D hd.pos hd.support
  refine ⟨K, hk, fun Z hZ hn => ?_⟩
  have he : ‖Z - z‖ ≺₀ 1 := by
    intro c hc
    filter_upwards [Metric.tendsto_nhds.mp hn c hc] with _ h
    simpa only [abs_norm, abs_one, mul_one, dist_eq_norm_sub] using h.le
  obtain ⟨a, g', hg', ha, hm, hb, he⟩ := l.wind_limit hz (fun _ => (hd.built _).wrap)
    (hd.clears _ hz) hg (fun _ => (hp _).wrap) hZ he
  have ha := Gauge.ofNorm_valid.cx.evValid.little_one.mp ha _ one_pos
  have hq : Ev (∃ q, OnShelf K q ∧ σ.Wind Z (Cx.map (Page.long θ).toLinearMap q) g') := by
    filter_upwards [ha, hg'] with _ ha hg'
    obtain ⟨_, hq, eq⟩ := hq _ ha
    exact ⟨_, hq, by rw [eq]; exact hg'⟩
  obtain ⟨q, hq⟩ := ev_exists.mp hq
  refine ⟨q, g', hq.mono And.left, hq.mono And.right,
    bound_of_diff st_valid.cx hm hg.echo.mid, hb, fun w x y => ?_⟩
  exact ((cx_bound Body.volume_valid).mp (he x y) w).map (.of_forall (fun _ h => h.1))

variable {t : Hy (Console θ)}

omit [Cusp.Engine] in
theorem soft {g : Hy (Cx (Song θ))} {dv : Hy (Cx G)} {ξ : Hy (Cx (Slots ℝ))}
    (hm : t.datum g ≲g[(stGauge θ θ.mid).cx] 1)
    (hb : Cx.map Song.body g ≲g[(Body.volume θ univ).cx] 1)
    (hv : ∀ w : ℂ, dv w ≲g[Ground.Iso low univ] 1)
    (hx : ξ ≲g[slotsGauge.cx] 1) :
    ∃ r : ℝ, Ev (t.Soft g dv ξ r) := by
  obtain ⟨m, -, hm⟩ := st_valid.cx.evValid.bound_one.mp hm
  obtain ⟨b, -, hb⟩ := Body.volume_valid.cx.evValid.bound_one.mp hb
  obtain ⟨v, -, hv⟩ := Ground.Iso_valid.cx.evValid.bound_one.mp
    ((cx_bound Ground.Iso_valid).mpr hv)
  obtain ⟨x, -, hx⟩ := slotsGauge_valid.cx.evValid.bound_one.mp hx
  refine ⟨max (max m b) (max v x), ?_⟩
  filter_upwards [hm, hb, hv, hx] with _ hm hb hv hx
  exact ⟨st_valid.cx.mono hm (le_max_of_le_left (le_max_left ..)),
    Body.volume_valid.cx.mono hb (le_max_of_le_left (le_max_right ..)),
    Ground.Iso_valid.cx.mono hv (le_max_of_le_right (le_max_left ..)),
    slotsGauge_valid.cx.mono hx (le_max_of_le_right (le_max_right ..))⟩

variable [LawAPI] [IsoAPI] [MeterAPI] [Extension.API] [Extension.Coupling]

/-- Bringing the two continuation arguments together. -/
theorem reverb [CircleAPI] (h : Nearby s t) (hc : s.Circle) :
    Reverb s.toRun s.cmd t.toRun t.cmd where
  pre := h.pre.poised
  post := h.post.mono (fun ht => ht.poised)
  circle := h.limit.circle hc
  cells := h.cells
  follows := h.follows
  hit := h.hit hc
  wind {z} hz {p g dv ξ} hw := by
    have hh := h.pre.poised
    obtain ⟨K, hk, cont⟩ := wind_limit h.limit hc hz hw.tape hw.wind
    refine ⟨K, hk, fun Z hZ hn => ?_⟩
    obtain ⟨q, g', hq, hg, hm, hb, hu⟩ := cont Z hZ hn
    have hne := norm_ne_zero_iff.mp (ne_of_eq_of_ne hz one_ne_zero)
    obtain ⟨ξ', hx, hx', hxn⟩ := twist_slots hh.east (inv_ne_zero hne) hw.valid Z⁻¹
      (hZ.mono (fun hz => by simp [hz])) (Filter.Tendsto.inv₀ hn hne)
    have hv (w : ℂ) :
        t.nextZ (g', ξ') w ≲g[Ground.Iso low univ] 1 ∧
        Approach (depth s.cmd) univ uf (fun _ => t.nextZ (g', ξ') w) (dv w) := by
      rw [hw.nextZ hh hz]
      simp only [nextZ_apply]
      apply h.response _ _ (hxn w) ((cx_bound slotsGauge_valid).mp hx' w)
      · refine IsoAPI.small_local (h.pre.depth.trans h.pre.top) (hw.clean_u hh hz w) ?_
        exact fun x _ => ⟨_, Icc_mem_nhds (sub_one_lt _) (lt_add_one _), hu w _ _⟩
      · exact ((cx_bound Body.volume_valid).mp hb w).map (.of_forall (fun _ h => h.1))
    obtain ⟨r, hr⟩ := soft hm hb (fun w => (hv w).1) hx'
    refine ⟨q, g', t.nextZ (g', ξ'), ξ', r, ?_, hq, hr, fun w => (hv w).2, hxn⟩
    filter_upwards [h.post, h.keys, h.follows.P, hZ, hq, hg, hx] with _ ht hk' hp hz hq hg hx
    exact ht.poised.mk_sustained hz (hk.built hq)
      (by rw [hp]; exact validTwist_keys hk' hx) hg

end Nearby

/-! ## Contracts at actual decks -/

open Cal

variable [SiteCore] [SiteData] [KeyAPI] [PaletteAPI] [IsoAPI]

theorem of_deck {e : Env} {laser : Bool} {s : Console e.θ}
    (h : Decking e laser s.toShow) (hk : Keyed e s.site s.cmd) : Sound s where
  on := h.duet.play
  ready := h.ready hk
  off := h.cues.k
  joinCh := h.duet.union
  guard := h.duet.shielded.east.guard
  arms := ⟨_, (h.palette hk).arms⟩
  period := (h.palette hk).wired.period
  depth := by
    have hp : Palette e laser s := h.palette hk
    rw [MR.depth, hp.stereo.job, h.duet.story.legit.job_loss]
    unfold Turf.xt
    upar at h.duet.play.valid.tower

/-- Higher regularity in an actual periodic solution follows by
identifying the extension as the canonical one. -/
public theorem boost [Extension.API] [Extension.Coupling] [ActAPI]
    {e : Env} {laser : Bool} {s : Console e.θ} (h : Latch e laser s)
    {p g dv} (ht : s.Hit s.cmd p g dv) :
    (Ground.Iso (e.θ.S * 97 / 100 - 1000) univ).mem dv := by
  have a := of_deck h.deck h.keyed
  rw [ht.nextE h.poised]
  exact (Extension.API.response a.range a.base (Sound.mem_gauge (ht.west h.poised)
    (slots_mem h.poised.east ht.valid))).2

variable [StateAPI] [LawAPI] [MeterAPI] [Extension.API] [Extension.Coupling]

public theorem makeAct : ActAPI where
  poised {_ _ s c} h hk := (of_deck (s := ⟨s, c⟩) h hk).poised

public theorem makeOcclusion [CircleAPI] [WiringAPI] : OcclusionAPI where
  persists {_ _ _} h {t} hc hl ha hd hk :=
    let hn := Nearby.of_close (t := t) (of_deck h.deck h.keyed)
      ((hd.and hk).mono (fun h => of_deck h.1 h.2)) hl hc ha
    (hn.reverb h.playable.circle).persists h.playable
  atlas h := by
    have hn := Nearby.refl (of_deck h.deck h.keyed)
    obtain ⟨_, hr, _, hk, hs, hc⟩ := (hn.reverb h.playable.circle).atlas h.playable
    refine ⟨_, hr, _, hk, hs, fun z hz b hb => ?_⟩
    obtain ⟨_, _, _, _, hw, ho, hq, hv⟩ := (ev_const.mp hc z hz).bound b hb
    exact ⟨_, _, _, _, hw, ho, hq.1, hq.2, hv.slice, hv.body, hv.iso, hv.slots⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Acoustic.makeAct Stabilization.Branching.Stab.Acoustic.makeOcclusion

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Acoustic

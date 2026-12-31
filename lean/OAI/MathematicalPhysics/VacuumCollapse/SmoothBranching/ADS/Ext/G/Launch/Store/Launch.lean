module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Coda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein

/-!
# Launch

Reflecting proof (ADS G end). We assemble the first checkpoint.

* For each paid lot, the optical input conditions are met (`amber`).
* Testing the cache on that lot after optical editing (`output`) gives
  a launch (`starts`).
* We have the lots, the catalysts and optical editing at arbitrarily
  large scales (`runs`).
* Hence the fixed nominal model is prepared (`makePrepared`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealArith

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Testing at the first rates

Prices going into strong tests.
-/

theorem relaxOn {I A B R' S J : Type} [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps I J] [Reps A R'] [Reps B S]
    {D : Set I} {p r q r' : ℝ} {period : A} {f : I → A → B}
    (a : q ≤ p) (b : r ≤ r') (h : StoredOn D p r period f) :
    StoredOn D q r' period f :=
  ⟨fun i e x => (h.price i e x).mono a, fun i e x => (h.hol i e x).mono (disc_anti b),
    h.tile, h.lift⟩

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

omit [Aria]

theorem fare_coarse : Check.coarse true d.r d.k ≤ 192*d.e/100 := by
  simp only [Check.coarse, Bool.cond_true]
  rarith [d.cash]

theorem fare_rim : Check.coarse true d.r d.k ≤ d.stakeHigh-2*R := by
  simp only [Check.coarse, Bool.cond_true]
  unfold stakeHigh
  rarith [d.cash]

theorem fare_few : Check.single true d.r d.k ≤ d.few := by
  simp only [Check.single, Bool.cond_true]
  unfold few
  rarith [d.cash]

theorem fare_many : Check.mean true d.r d.k ≤ d.many := by
  simp only [Check.mean, Bool.cond_true]
  unfold many
  rarith [d.cash]

theorem fare_wave : Check.wavePrice true d.r d.k ≤ d.first := by
  simp only [Check.wavePrice, Bool.cond_true]
  unfold first
  rarith [d.cash]

theorem fare_cross : Check.crossPrice true d.r d.k ≤ d.second := by
  simp only [Check.crossPrice, Check.wavePrice, Bool.cond_true]
  unfold second
  rarith [d.cash]

theorem fare_phase : Check.phasePrice true d.r ≤ -102*d.r/100 := by
  simp only [Check.phasePrice, Bool.cond_true]
  rarith [d.cash]

theorem fare_geom : 0.98*d.k*d.r ≤ d.first := by
  unfold first
  rw [show (0.98:ℝ) = 98/100 by norm_num]
  rarith [d.cash]

theorem fare_close : 0.9*d.k*d.r ≤ d.traceFee := by
  unfold traceFee
  rw [show (0.9:ℝ) = 9/10 by norm_num]
  rarith [d.cash]

theorem fare_r : R ≤ Check.rate true d.r := by rarith [d.rates, d.cash]

theorem aisle_of {x} (a : x ∈ Check.Collar true d.r) : x ∈ aisle := by
  have t : Price (d.r*(σG/500)) (z x) :=
    (by simpa only [zero_add] using! (Price.ofNat 3).mul (Price.mon _) :
      Price (d.r*(σG/500)) (3 * Check.width d.r)).of_abs_le (le_trans a (le_abs_self _))
  exact t.high (by unfold rent; rarith [d.cash])

end Lot

/-!
## Through the windows

Reading launch wave tests.
-/

open Filter

theorem around [Aria] {x} (a : x ∈ Heart) : ∀ᶠ y in nhdsZ x, y ∈ Heart :=
  (eventually_high_nhdsZ R).mono fun _ b => Heart.disc_subset a b

theorem stretch [Loom] [Dress] [Beacon] [Lens] [Aria] [Aurora] [Aria.Sound] [Aria.OK] [Nest]
    {u v : K} (e : u ≤ v) {l i x} (b : Here l i u x) : Here l i v x :=
  let ⟨_, a, h⟩ := here_iff.mp b
  here_iff.mpr ⟨_, a, h.trans e⟩

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [Aurora] [Aria.Sound] [Nest] [FrameTheory] [Drums.Theory]
variable (L : Ray.Edit)

variable [AxK.Theory] [Aria.OK] {x : KV 4} {l : Label K} {i : Bool}

omit [Nest] [Aria.OK] in
theorem cached_vector (a : x ∈ Heart) :
    (d.cache L).dphase l i x = d.vector l i x :=
  grad_congr ((around a).mono fun _ b => d.cached_phase L b l i)

omit [AxK.Theory] in
theorem narrow (b : ¬ (d.seed L).Here l i (Check.thin true) x) :
    ¬ Here l i 0.5 x :=
  fun h => b (stretch (by norm_num [Check.thin]) h)

omit [AxK.Theory] in
theorem broad (b : (d.seed L).Here l i (Check.wide true) x) : Here l i 1 x :=
  stretch (by norm_num [Check.wide]) b

variable [ArcTheory] (hl : l ∈ d.grid.set)
include hl

theorem cached_gauge (a : x ∈ Heart) (b : Check.onset true ≤ z x) :
    (d.cache L).gauge (d.seed L) l i x = 0 := by
  rw [Cache.gauge, d.cached_dg L hl a]
  exact d.gauge hl (heart a) ((show (0.01:K) ≤ Check.onset true by norm_num [Check.onset]).trans b)

variable [Tor.Actual] [Nest.OK]

section
variable [Capsule.Fitted] [Spoke] [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

theorem impact (a : z x = 0) (b : (d.seed L).Here l i (Check.wide true) x) :
    (d.cache L).phase l x i = (d.seed L).wallPhase d.c d.r l x :=
  (d.cached_phase L (story_heart (Bed.wall a)) l i).trans (d.wall_phase hl a (d.broad L b))

end

variable [DressBasic] [StrandTheory] [WireOK] [WireCore]

theorem dark (a : x ∈ Heart) (b : ¬ Here l i 0.5 x) :
    (d.cache L).geom l x i = 0 :=
  (d.cached_geom L a l i).trans (d.support hl (heart a) b)

theorem g_off (a : x ∈ Heart) (b : ¬ (d.seed L).Here l i (Check.thin true) x) :
    (d.cache L).dg l i x = 0 := by
  rw [d.cached_dg L hl a, dg, d.support hl (heart a) (d.narrow L b), smul_zero]

variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable [Spoke] [Capsule.Fitted]

theorem glow (a : x ∈ Heart) (b : (d.seed L).Here l i (Check.wide true) x) :
    Price d.target ((d.cache L).phaseError (d.seed L) d.c d.r l i x) := by
  simp only [Cache.phaseError, d.cached_vector L a, d.cached_g L a]
  exact ⟨d.phase_error hl (heart a) (d.broad L b), d.null hl (heart a) (d.broad L b)⟩

end Lot

/-!
## In the amber

Preparing the optical work.
-/

omit [Request] [Design] [Block] in
theorem zero_fee {A} [Prices A] [AddCommGroup A] [PriceGroup A] {p} {x : A} (e : x = 0) :
    Price p x :=
  e.symm ▸ Price.zero

attribute [local instance] makeFoundry

section
variable [Nest] [Aria] [Loom] [Dress]

theorem fixed_cargo {s : Seed K} {M : Bed.Stock} {f : Cloth} (e : s = cargo M f) :
    s = { Foundry.model.seed with
      cloth := s.cloth, charge := s.charge,
      ink := s.ink, pot := s.pot } := by
  subst s
  rfl

theorem close_cargo {M : Bed.Stock} {f : Cloth} {p}
    (a : Price p (M.charge - nominal.charge))
    (b : ∀ x, Price p (M.ink x - nominal.ink x))
    (c : ∀ x, Price p (M.pot x - nominal.pot x))
    (m : ∀ x, Price p (f x - Nest.seed.cloth x)) :
    (cargo M f).CloseTo Foundry.model.seed p := by
  refine ⟨rfl, a, ?_, ?_, ?_, ?_, b, m, ?_, ?_, c, ?_, ?_⟩ <;>
    exact fun _ => zero_fee (sub_self _)

end

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [Nest]

/-- Keep the optics from the nest. -/
def dawn : Ray.Edit :=
  ⟨Nest.seed.face, Nest.seed.loft, Nest.seed.freq, fun _ _ _ => 0⟩

variable [Aurora] [Aria.Sound] [FrameTheory] [Drums.Theory]

section
variable [Tor.Actual] [Nest.OK]

theorem dawn_eq : d.seed dawn = cargo d.bed d.cachecloth := by
  exact congrArg (fun b => { Nest.seed with
    toBooth := b, charge := d.bed.charge, ink := d.bed.ink, pot := d.bed.pot, cloth := d.cachecloth })
    Nest.OK.booth.symm

end

variable (L : Ray.Edit)
variable [Aria.OK]

theorem grid_of {l} (hl : l ∈ (d.c.labels (d.seed L).beats).set) : l ∈ d.grid.set :=
  d.labels L ▸ hl

variable [AxK.Theory] [ArcTheory]

theorem phase_stored [ElemTheory] :
    StoredOn (d.c.labels (d.seed L).beats).set (Check.phasePrice true d.r)
      (Check.rate true d.r) ticks.spacePer (d.cache L).phase := by
  rw [d.labels]
  exact relaxOn d.fare_phase d.fare_r d.lemp_stored

variable [TransferTheory] [FilterTheory]

theorem geom_stored [ElemTheory] {p} (a : p ≤ d.first) :
    StoredOn (d.c.labels (d.seed L).beats).set p (Check.rate true d.r)
      ticks.spacePer (d.cache L).geom := by
  rw [d.labels]
  exact relaxOn a d.fare_r d.silk_stored

omit [TransferTheory] [FilterTheory] in
theorem phase_slow {l} (hl : l ∈ (d.c.labels (d.seed L).beats).set) :
    Ray.Mellow (d.seed L) ((d.cache L).phase l) :=
  ((Pack.pi d.phase_pack).each (d.grid_of L hl)).soft.congr
    (fun _ a => funext fun i => (d.cached_phase L a l i).symm)

theorem geom_slow {l} (hl : l ∈ (d.c.labels (d.seed L).beats).set) :
    Ray.Mellow (d.seed L) ((d.cache L).geom l) :=
  ((Pack.pi d.geom_pack).each (d.grid_of L hl)).soft.congr
    (fun _ a => funext fun i => (d.cached_geom L a l i).symm)

variable [Spoke] [Tor.Actual] [Nest.OK] [GenericTheory] [IntegrationTheory]

theorem mild : Ray.Mellow (d.seed L) (d.seed L).g :=
  d.crate_piece.soft.congr fun _ a => (d.cached_g L a).symm

variable [DressBasic] [StrandTheory] [WireOK] [WireCore]
variable [Capsule.Fitted] [ElemTheory] [Capsule.Chart] [Capsule.Theory] [Capsule.OK]
  [Capsule.Pin] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [Silk.Weave]

theorem dawn_ready :
    (d.seed dawn).Ready (Check.softPrice true d.r) (Check.rate true d.r) := by
  rw [d.dawn_eq]
  have h : deposit ≤ R := by unfold deposit R; price []
  exact cargo_ready (M:=d.bed) rfl d.bed_paid.toGood d.cache_stored
    (by rarith [d.rates, d.cash, h]) (h.trans d.fare_r) d.rates.1 d.rates.2

theorem dawn_close :
    (d.seed dawn).CloseTo Foundry.model.seed (0.9*d.k*d.r) := by
  rw [d.dawn_eq]
  have h := d.data_change
  have c := d.fare_close
  have b : 0.9*d.k*d.r ≤ 96*d.e/100 := c.trans (by unfold traceFee; linarith only [pos])
  exact close_cargo (h.1.mono c) (fun x => (h.2.1 x).mono c) (fun x => (h.2.2 x).mono c)
    (fun x => (d.cache_close x).mono b)

theorem amber :
    Ray.Amber (d.seed dawn) (d.cache dawn) d.c d.r d.k where
  catalyst := d.kit.good
  fixed := fixed_cargo d.dawn_eq
  ready := d.dawn_ready
  close := d.dawn_close
  slow := d.mild dawn
  phase := d.phase_stored dawn
  geom := d.geom_stored dawn d.fare_geom
  phase_slow := d.phase_slow dawn
  geom_slow := d.geom_slow dawn
  off hl _ _ a := d.dark dawn (d.grid_of dawn hl) (lane le_rfl a.1)
  near hl _ _ a := d.glow dawn (d.grid_of dawn hl) (lane le_rfl a.1)

end Lot

/-!
## Lifting Einstein prices to the cache

Equal germs of the dress and seed metrics.
-/

section

open WAction

structure Along (x : KV 4) (g g' : Cloth) : Prop where
  cached : g =ᶠ[nhdsZ x] g'
  hol : HolAt g' x

namespace Along
variable [Cal.ZoomTheory] {x : KV 4} {g g' h h' : Cloth} (e : Along x g g')
include e

omit [Cal.ZoomTheory] in
theorem nice : Cal.niceM g' x := Cal.niceM_zoom.mpr e.hol

omit [Cal.ZoomTheory] in
theorem reg : HolAt g x := e.hol.congr e.cached.symm

theorem jet_eq : jet g x = jet g' x :=
  ((jet_slot x).congr e.nice e.cached.symm).symm

theorem wjet_eq : wjet omega g x = wjet omega g' x :=
  ((wjet_slot omega x).congr e.nice e.cached.symm).symm

theorem data_eq : data omega 0 g x = data omega 0 g' x :=
  (data_congr' omega e.nice e.cached.symm rfl).symm

theorem main : B omega g x = B omega g' x := congrArg (Raw.T .ein) e.data_eq

variable (m : (g x).det ≠ 0) (w : HolAt omega x) (k : Along x h h')
include m w k

theorem one : difZ (fun f => B omega f x) g h = dB omega g' h' x := by
  rw [Einstein.difZ_eq_dB e.reg m k.reg w]
  unfold dB dT
  rw [e.data_eq, k.wjet_eq]

theorem two : difZ (fun f => difZ (fun f => B omega f x) f h) g h = d2B omega g' h' h' x := by
  rw [Einstein.difZ2_eq_d2B e.reg m k.reg k.reg w]
  unfold d2B d2T
  rw [e.data_eq, k.wjet_eq]

end Along

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [Aurora] [Aria.Sound] [Nest] [FrameTheory] [Drums.Theory]
variable (L : Ray.Edit)
variable [AxK.Theory] [Aria.OK] [Spoke] [Tor.Actual] [Nest.OK] [ArcTheory]
variable {x : KV 4} {l : Label K}
variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable (a : x ∈ Heart)
include a

theorem low : Low 0 ((d.seed L).g x).det :=
  (d.cached_g L a).symm ▸ (d.crate_pass (heart a)).low

theorem along : Along x (d.seed L).g d.crate :=
  ⟨(around a).mono fun _ => d.cached_g L, (d.crate_pass (heart a)).token.holAt⟩

def branch (l i b) := fun y => axis b ((d.cache L).dg l i y)

variable [ElemTheory]

omit [Spoke] [Tor.Actual] [Nest.OK] [Nest] [GenericTheory] [IntegrationTheory] in
theorem branch_along (hl : l ∈ d.grid.set) (i b) :
    Along x (d.branch L l i b) (d.du l i b) :=
  ⟨(around a).mono fun _ c => congrArg (axis b) (d.cached_dg L hl c i),
    (d.du_token hl i b (heart a)).holAt⟩

variable [Cal.ZoomTheory]

theorem reclaim (hl : l ∈ d.grid.set) (i b) :
    (difZ (fun g => difZ (fun v => B omega v x) g (d.branch L l i b))
      (d.seed L).g (d.branch L l i b)) = d.tax d.crate l i b x :=
  (d.along L a).two (d.low L a).ne_zero ⟨_, omegaHol (heart a)⟩ (d.branch_along L a hl i b)

theorem cache_ein :
    (d.cache L).einMean (d.seed L) d.c x =
      B omega d.crate x + ∫ᶻ l, d.duty d.crate l x ∂d.grid := by
  simp only [Cache.einMean, prepaid, d.labels]
  refine congrArg₂ (· + ·) (d.along L a).main (integralZ_congr ?_)
  intro l hl
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·)
    (d.reclaim L a hl i true) (d.reclaim L a hl i false)

variable [WAction.Theory]

theorem einMean (b : srad x ≤ K.pi/2) :
    Price (Check.mean true d.r d.k) ((d.cache L).einMean (d.seed L) d.c x) := by
  rw [d.cache_ein L a]
  exact (d.effective (heart a) b).mono (d.fare_many.trans (by unfold many; rarith [d.cash]))

theorem ein :
    Price (Check.coarse true d.r d.k) ((d.seed L).ein x) := by
  rw [Seed.ein, (d.along L a).main]
  exact (d.coarse (heart a)).mono d.fare_coarse

theorem einLeg (hl : l ∈ d.grid.set) (i) :
    Price (Check.single true d.r d.k) ((d.cache L).einLeg (d.seed L) l i x) := by
  have h b : Price (Check.single true d.r d.k)
      (difZ (fun g => B omega g x) (d.seed L).g (d.branch L l i b)) := by
    rw [(d.along L a).one (d.low L a).ne_zero ⟨_, omegaHol (heart a)⟩ (d.branch_along L a hl i b)]
    exact (d.single (heart a) hl i b).mono (d.fare_few.trans (by unfold few; rarith [d.cash]))
  rw [Cache.einLeg, var1, tint, Tint.price_iff (A:=Sq 4 K), Tint.re_pack, Tint.im_pack]
  exact ⟨h true, h false⟩

omit a
variable [DressBasic] [StrandTheory] [WireOK] [WireCore]
variable [Capsule.Fitted] [Capsule.Chart] [Capsule.Theory] [Capsule.OK] [Capsule.Pin]
  [Cabinet.Theory] [RotorTheory]

theorem rim (w : z x = 0) : Price (Check.coarse true d.r d.k) ((d.seed L).rim x) := by
  rw [Seed.rim, (d.along L (story_heart (Bed.wall w))).jet_eq]
  exact (d.rim_fee w).mono d.fare_rim

end Lot

end

/-!
## With the lights on

Launch tests after the optical edits.
-/

theorem cut : -(0.5:K) ≤ -1/4 := by norm_num

theorem core [Aria] [Aurora] [Aria.Sound] : ticks.Lane (-1/4) ⊆ Heart := lane cut

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

theorem testing [Aurora] [Aria.Sound] : ticks.Lane (-1/4) ∪ Check.Collar true d.r ⊆ Heart :=
  Set.union_subset core (fun _ a => story_heart (floor_rent (d.aisle_of a)))

variable [Aurora] [Aria.Sound] [Nest] [FrameTheory] [Drums.Theory]
variable (L : Ray.Edit)
variable [AxK.Theory] [Aria.OK] [Spoke] [Tor.Actual] [Nest.OK] [ArcTheory]
variable {x : KV 4} {l : Label K}
variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable [DressBasic] [StrandTheory] [WireOK] [WireCore]
variable [Capsule.Fitted] [ElemTheory] [Capsule.Chart] [Capsule.Theory] [Capsule.OK]
  [Capsule.Pin] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable (w : Ray.Lit (d.seed L) (d.cache L) d.c d.r d.k)
include w

theorem bounds :
    Check.Bounds true (d.seed L) (d.cache L) d.c d.r d.k where
  soft := relax (d.rates.1.trans (by linarith only [pos])) d.rates.2 (d.soft_stored L)
  phase := d.phase_stored L
  geom := d.geom_stored L d.fare_wave
  light := w.light
  coat := by
    rw [d.labels]
    exact relaxOn d.fare_wave d.rates.2 (d.coat_stored L)
  cross := by
    rw [d.labels]
    exact relaxOn d.fare_cross d.rates.2 (d.cross_stored L)

theorem safe : Check.Guard (d.seed L) (-1/4) (d.cache L) d.r where
  det _ a := ((d.low L (dom cut a)).mon_lt_abs d.kit.pos).le
  radius _ a := d.pen_radius (heart (dom cut a))
  fabric _ a := ((d.base_low L (d.aisle_of a)).mon_lt_abs d.kit.pos).le
  opt := w.guard

theorem one_leg (hl : l ∈ (d.c.labels (d.seed L).beats).set) (i) :
    Check.Leg true (d.seed L) (-1/4) (d.cache L) d.c d.r d.k l i :=
  let h := d.grid_of L hl
  { phase _ a := d.glow L h (d.testing a)
    wall _ a b := zero_fee (sub_eq_zero.mpr (d.impact L h a b))
    ein _ a := d.einLeg L (core a) h i
    gauge _ a b := zero_fee (d.cached_gauge L h (core a) b)
    opt := w.single hl i
    fit _ a := (d.fitLeg L (d.aisle_of a) h i).mono d.fare_few
    wave _ a := (d.waveLeg L (d.aisle_of a) h i).mono d.fare_few
    g_off _ a b := zero_fee (d.g_off L h (core a) b)
    a_off := w.a_off hl i
    leg_off _ a b := zero_fee (d.away_wall L (d.aisle_of a) h (d.narrow L b)).1
    mixed_off _ a b := zero_fee (d.away_wall L (d.aisle_of a) h (d.narrow L b)).2 }

variable [Silk.Ward]

theorem one_wave (hl : l ∈ (d.c.labels (d.seed L).beats).set) :
    Check.Wave true (d.seed L) (-1/4) (d.cache L) d.c d.r d.k l where
  leg := d.one_leg L w hl
  collapse _ a := zero_fee (d.collapse L a (d.grid_of L hl))
  mixed _ a := (d.waveMixed L (d.aisle_of a) (d.grid_of L hl)).mono d.fare_many

variable [Silk.Weave]

theorem average :
    Check.Mean true (d.seed L) (-1/4) (d.cache L) d.c d.r d.k where
  ein _ a := d.einMean L (core a) a.2
  opt := w.opt
  fit _ a := (d.fitMean L (d.aisle_of a)).mono d.fare_many
  wave _ a := (d.waveMean L (d.aisle_of a)).mono d.fare_many
  collapse _ a := (d.collapseMean L a).mono d.fare_many

theorem output :
    Check.Output (d.seed L) (-1/4) (d.cache L) d.c d.r d.k where
  ready := w.ready
  tests := {
    bounds := d.bounds L w
    pen := d.pen_score L.freq (g := (d.seed L).g) (fun _ => d.cached_g L)
    coarse := ⟨fun _ a => d.ein L (core a), w.coarse, fun _ => d.rim L⟩
    mean := d.average L w
    waves := fun _ => d.one_wave L w
  }
  guard := d.safe L w

omit w

open Ultra

/-- Launch from a lot whose catalyst has suitable real data, if optical edits are available. -/
theorem starts
    (raw : Hy (Catalyst ℝ))
    (goodR : Ev (raw.GoodR (freqR d.r)))
    (fine : ∀ n, Ev (raw.FineR n (freqR d.r) Foundry.model.rawTicks.slack))
    (read : d.c.Fits raw)
    (ray : ∀ t w, Ray.Amber t w d.c d.r d.k →
      ∃ u : Ray.Edit, Ray.Lit (u.seed t) (u.cache w) d.c d.r d.k) :
    Foundry.model.Starts d.k d.r := by
  obtain ⟨u, h⟩ := ray _ _ d.amber
  have e : Ray.Lit (d.seed u) (d.cache u) d.c d.r d.k := h
  exact ⟨raw, d.c, goodR, fine, read, d.kit.good, _, e.close, _, d.output u e⟩

end Lot

/-!
## The first launch exists

Selecting scales; preparation of the model.
-/

open Ultra

variable [Aria] [Aurora] [Aria.Sound]

theorem slack_high : High 1 ticks.slack :=
  Aria.Sound.slack_eq.symm ▸ (Price.mon _).high (by norm_num)

variable [Loom] [Dress]

section

variable [Beacon] [Lens] [Aria.OK]

theorem beats_int : IntK Dress.D :=
  Aria.OK.beats ▸ (by simpa only [add_halves] using good.beats_int.add good.beats_int)

theorem beats_price {r : ℝ} (b : R ≤ r * σG / 100000000) :
    Price (-(r * σG)) Dress.D := by
  rw [← Aria.OK.beats]
  exact (Aria.Sound.frugal.data 8).mono (by change _ ≤ -cost; rarith [gap, pos, b])

end

variable [Nest] [Wire] [Tor.Actual] [Nest.OK]

omit [Aurora] [Aria.Sound] in
theorem slack_read : Reads ticks.slack Foundry.model.rawTicks.slack :=
  ticks_eq ▸ Nest.OK.good.reads 13

variable [Beacon] [Lens] [Aria.OK] [Catalyst.Theory]

theorem matches_catalyst {r : ℝ} (a : 10 ≤ r) (b : R ≤ r * σG / 100000000) :
    ∃ raw : Hy (Catalyst ℝ), ∃ c : Catalyst K,
      Ev (raw.GoodR (freqR r)) ∧
      (∀ n, Ev (raw.FineR n (freqR r) Foundry.model.rawTicks.slack)) ∧
      c.Fits raw ∧ c.Kit Dress.D r ∧ c.Balance Dress.D r := by
  obtain ⟨_, _, g, h, e, good, _, t⟩ := Catalyst.Theory.launch a slack_read slack_high
  exact ⟨_, _, g, h, e, Catalyst.Theory.kit good (by linarith only [a]) (beats_price b) beats_int,
    t _ (beats_price b) beats_int⟩

variable [Shade] [Capsule] [FrameTheory] [Drums.Theory] [AxK.Theory] [Spoke] [ArcTheory]
variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable [DressBasic] [StrandTheory] [WireOK] [WireCore]
variable [Capsule.Fitted] [ElemTheory] [Capsule.Chart] [Capsule.Theory] [Capsule.OK]
  [Capsule.Pin] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [Silk.Ward] [Silk.Weave] [RibbonTheory] [Slices.Theory] [Ray.Theory]

theorem runs : ∀ᶠ k in atTop, ∀ᶠ r in atTop, Foundry.model.Starts k r := by
  obtain ⟨C, a, m⟩ := RibbonTheory.music
  filter_upwards [Slices.Theory.pay C a, Ray.Theory.light,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((C+1)*100000000))]
    with k pay light height
  filter_upwards [pay, light, m, eventually_ge_atTop 10, eventually_ge_atTop (R*100000000/σG)]
    with r p q music hi rich
  have cost : R ≤ r*σG/100000000 := by rarith [rich]
  obtain ⟨raw, c, g, f, e, kit, balance⟩ := matches_catalyst hi cost
  obtain ⟨w, mw⟩ := music
  obtain ⟨s, hs⟩ := p w c 1 (one_pow _) ⟨_, mw⟩ kit.good balance
  let d : Lot := ⟨k, C, r, a, height, cost, c, kit, balance, w, mw, s, hs⟩
  exact d.starts raw g f e (fun t v => q t v c)

theorem makePrepared : Foundry.Prepared :=
  ⟨fun k₀ =>
    let ⟨_, h, m⟩ := ((eventually_ge_atTop k₀).and runs).exists
    ⟨_, h, fun r₀ => ((eventually_ge_atTop r₀).and m).exists⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Store.makePrepared

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

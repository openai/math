module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray.Amber

/-!
# Sounding the result at the wall

Reflecting proof (ADS G end). After dressing the launch we get high prices also for
the Yang–Mills effective residuals. We transfer these to
the cache.

* `mid`: pure slow kit at the polished lining.
* `finish`: the same kit but including the Yang–Mills soft
  response.
* `stage`: Taylor estimate from the exact replay calculation
  to the finish.
* `paid_fit`, `paid_wave`, `paid_collapse`: effective estimates.
* `seed`, `cache`: launch data, parameterized by optical choices.
  We check the wall wave conditions (including mixed interactions)
  without needing these choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

namespace Lot
open scoped RealArith

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro

open Cache (traceZ)

/-! ## Rates of the payment -/

section
omit [Aria]
abbrev turn := 191*d.e/100
abbrev few := 285*d.e/100
abbrev many := 380*d.e/100
theorem turn_ok : R ≤ d.turn := by unfold turn; rarith [d.cash]

theorem fee_few : d.few ≤ d.first+d.turn-2*d.band := by
  unfold few first turn
  rarith [d.cash, d.thin]

theorem fee_many : d.many ≤ d.first+d.first+d.turn-2*d.band := by
  unfold many first turn
  rarith [d.cash, d.thin]

theorem fee_total :
    d.many ≤ 2*d.turn-2*d.band ∧
      d.many ≤ -(d.r/500)+(d.first+d.first+d.turn-2*d.band) := by
  unfold many first turn
  constructor <;> rarith [d.cash, d.thin]

theorem fee_slow : d.many ≤ d.shelfPrice - 100*R - 15*R := by
  unfold many shelfPrice
  rarith [d.cash]
end

/-!
## Effective playing field

The final pure and soft contributions.
-/

def chorus (x) := ∫ᶻ l, d.soft l x ∂d.grid

def extra (x) :=
  ∫ᶻ l, Tint.re (traceZ (d.mixed l) x) ∂d.grid

variable {x : KV 4} {l : Label K}

omit [Aria] in
theorem site (a : x ∈ aisle) : Room d.band x :=
  ⟨a, by unfold band rent; rarith [d.cash]⟩

variable [FrameTheory]
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke] [Nest] [Tor.Actual]
  [Nest.OK] [ArcTheory]

section

variable [ElemTheory]
variable (hl : l ∈ d.grid.set) (a : x ∈ aisle)
include hl a

theorem leg_fee (i) : Token d.band d.first (d.leg l i) x :=
  (d.leg_bolt i).token d.thin.1 hl (floor_rent a)

theorem mixed_fee : Token d.band (d.first+d.first) (d.mixed l) x :=
  (d.mixed_bolt.token d.thin.1 hl (floor_rent a)).mono (by unfold second first; linarith only)

end

section

variable [Capsule.Chart] [Capsule.Theory] [Capsule.Pin] [ElemTheory] [IntegrationTheory]

theorem chorus_collapse (a : z x = 0) :
    traceZ d.chorus x + (2 : K) • d.extra x = 0 := by
  have c : Choir d.grid (disc R x) d.soft d.chorus :=
    d.soft_dyed.toBolt.choir le_rfl (Bed.wall a)
  have e : (∫ᶻ l, traceZ (d.soft l) x ∂d.grid) = traceZ d.chorus x :=
    ((c.sum mem_disc_self).pair ((c.dif _).sum mem_disc_self)).val
  rw [← e, extra, ← integralZ_smul, ← neg_eq_iff_add_eq_zero, ← integralZ_neg]
  exact integralZ_congr fun _ hl => neg_eq_iff_add_eq_zero.mpr (d.collapse_soft hl a)

end

variable [GenericTheory] [IntegrationTheory]

theorem chorus_row : Row d.stakeHigh d.chorus :=
  (d.soft_dyed.toBolt.total d.mass).mono (by unfold stakeHigh second; rarith [d.cash])

theorem chorus_turn : Row d.turn d.chorus :=
  d.chorus_row.mono (by unfold turn stakeHigh; rarith [d.cash])

variable [Drums.Theory]

/-- After the pure slow correction. -/
abbrev mid := rig d.lining

/-- After also adding back the soft correction. -/
def finish := addPaint d.mid d.chorus

variable [Capsule.Chart] [TransferTheory] [FilterTheory] [ElemTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [Capsule.Theory] [Capsule.OK] [Capsule.Pin] [DressBasic] [StrandTheory] [WireOK] [WireCore]

theorem mid_step (a : x ∈ aisle) :
    Bend (d.site a).hall d.turn d.start d.mid := by
  refine d.entry.bend d.shelf ?_ (pos.trans_le d.turn_ok) _
  intro y b
  rw [← sub_add_sub_cancel _ (d.lining y), ← sub_add_sub_cancel (d.lining y) (d.cloth y)]
  exact ((d.shelf.clean_fee b).mono (by unfold shelfPrice turn; rarith [d.cash])).add
    (((d.lining_change.price b).mono (by unfold stakeHigh turn; rarith [d.cash])).add
      ((d.entry.clean_fee b).sub_symm.mono (by unfold stakeHigh turn; rarith [d.cash])))

theorem finish_step (a : x ∈ aisle) :
    Bend (d.site a).hall d.turn d.start d.finish :=
  Bend.addPaint _ (d.mid_step a) d.shelf.play d.chorus_turn d.turn_ok

theorem finish_play : SlowPlay d.finish :=
  d.shelf.play.add d.chorus_turn d.turn_ok

theorem finish_row : Row (0-2*R) d.finish.A :=
  d.shelf.row_A.add (d.chorus_turn.mono (by linarith only [pos, d.turn_ok]))

theorem finish_skew (a : x ∈ story) : Drum.skew (d.finish.A x) = d.finish.A x := by
  have t : Drum.skewLinear (d.mid.A x) = d.mid.A x :=
    mem_of_mem_nhdsZ (S:={y | Drum.skewLinear (d.mid.A y) = d.mid.A y}) (x:=x)
      (d.shelf.played a).skew
  have e := ((d.soft_dyed.toBolt.choir le_rfl a).sum mem_disc_self).linear Drum.skewLinear
  have k : Drum.skewLinear (d.chorus x) = d.chorus x :=
    e.val.symm.trans (integralZ_congr fun l hl => d.soft_dyed.skew_eq hl a)
  change Drum.skewLinear (d.mid.A x + d.chorus x) = d.mid.A x + d.chorus x
  rw [map_add, t, k]

/-!
## Effective price per label

Wave equations after paying.
-/

section

variable (hl : l ∈ d.grid.set) (a : x ∈ aisle)
include hl a

theorem hit_wave (i) : Price d.few (waveGear.first x d.finish (d.leg l i)) := by
  have t : Price d.few (waveGear.first x d.finish (d.leg l i) -
      waveGear.first x d.start (d.leg l i)) :=
    (waveGear.first_bend (d.finish_step a) (d.leg_fee hl a i)).mono d.fee_few
  rwa [(d.concert hl (floor_rent a)).single, sub_zero] at t

theorem hit_fit (i) :
    Price d.few (fabricGear.first x d.finish (d.leg l i) - d.dg l i x) := by
  rw [← (d.concert hl (floor_rent a)).fabric]
  exact (fabricGear.first_bend (d.finish_step a) (d.leg_fee hl a i)).mono d.fee_few

theorem hit_mixed : Price d.many (waveGear.mixed x d.finish (d.mixed l) (d.leg l)) := by
  have t : Price d.many (waveGear.mixed x d.finish (d.mixed l) (d.leg l) -
      waveGear.mixed x d.start (d.mixed l) (d.leg l)) :=
    (waveGear.mixed_bend (d.finish_step a) (d.mixed_fee hl a) (d.leg_fee hl a)).mono d.fee_many
  rwa [(d.concert hl (floor_rent a)).mixed, sub_zero] at t

end

/-!
## Effective mean price

Wave and fabric means.
-/

section

variable (a : x ∈ aisle)
include a

section
variable {B B' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B'] [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']
include B'

theorem stage (g : Gear B) :
    Price d.many (g.mean d.grid x d.finish d.leg - g.act x d.mid -
      ∫ᶻ l, g.soft x d.start (d.soft l) (d.leg l) ∂d.grid) := by
  have t := floor_rent a
  have h := d.thin.1
  have k := (d.chorus_row.token t).holAt
  exact g.late (d.mid_step a) (d.finish_step a)
    ((d.soft_dyed.toBolt.narrow h).choir h t) k (d.shelf.play.add_step _ k)
    (fun i => ⟨_, (d.leg_bolt i).choir h t⟩)
    (fun _ hl => d.leg_fee hl a) d.mass d.fee_total.1 d.fee_total.2
end

theorem slow_wave : Price d.many (waveGear.act x d.mid) :=
  (d.bed_paid.wave (floor_rent a)).mono
    (d.fee_slow.trans (show _ ≤ _-5*R by linarith only [pos]))

theorem paid_wave : Price d.many (waveGear.mean d.grid x d.finish d.leg) := by
  have t := d.stage a waveGear
  have e : (∫ᶻ l, waveGear.soft x d.start (d.soft l) (d.leg l) ∂d.grid) = 0 :=
    (integralZ_congr fun _ hl => (d.concert hl (floor_rent a)).soft).trans (integralZ_zero _)
  rw [e, sub_zero] at t
  simpa only [sub_add_cancel] using t.add (d.slow_wave a)

theorem slow_fit : Price d.many (fabricGear.act x d.mid - d.lining x) := by
  change Price _ ((rig _).g x - _)
  rw [d.shelf.fabric (floor_rent a)]
  exact (d.shelf.clean_fee (floor_rent a)).mono (by linarith only [pos, d.fee_slow])

theorem paid_fit : Price d.many (fabricGear.mean d.grid x d.finish d.leg - d.crate x) := by
  have t := (d.stage a fabricGear).add (d.slow_fit a)
  change Price _ (_ - _ - d.patchwork x + (_ - (d.crate x - d.patchwork x))) at t
  rw [sub_right_comm, sub_add_sub_cancel, sub_sub_sub_cancel_right] at t
  exact t

end

/-!
## The collapse price

Cauchy error after adding mixed sector.
-/

abbrev pulse (x) := ticks.drum.initial d.bed.charge d.bed.pot x

theorem trace_collapse (a : z x = 0) :
    traceZ d.finish.A x + (2 : K) • d.extra x = traceZ d.mid.A x := by
  have s := Bed.wall (r:=R) a
  have h := (d.shelf.row_A.token s).holAt
  have k := (d.chorus_row.token s).holAt
  have e : traceZ d.finish.A x = traceZ d.mid.A x + traceZ d.chorus x :=
    Prod.ext rfl (h.difZ_add k _)
  rw [e, add_assoc, d.chorus_collapse a, add_zero]

theorem paid_collapse [Silk.Weave] [Silk.Ward] (a : z x = 0) :
    Price d.many (traceZ d.finish.A x + (2 : K) • d.extra x - (0, d.pulse x)) := by
  rw [d.trace_collapse a]
  refine ⟨?_, (d.bed_paid.slope a).mono d.fee_slow⟩
  have e : d.mid.A x = 0 := (d.shelf.canvas (Bed.wall a)).made.zero a
  change Price _ (d.mid.A x - 0)
  rw [sub_zero, e]
  exact .zero

/-!
## Back to the wall

Raw metric wall error and comparison with nominal gauge.
-/

theorem crate_bed (a : x ∈ story) :
    Price d.stakeHigh (d.crate x - d.bed.g x) := by
  have b := (d.shelf.clean_fee a).sub_symm.mono
    (show d.stakeHigh ≤ _ by unfold stakeHigh shelfPrice; rarith [d.cash])
  rw [← sub_add_sub_cancel _ (d.lining x)]
  refine Price.add ?_ b
  simpa [lining] using d.total_row.price a

theorem crate_token (a : x ∈ story) :
    Token R d.stakeHigh (d.crate - d.bed.g) x :=
  ⟨(d.crate_piece.row.hol a).sub (d.shelf.canvas a).hol,
    fun _ b => d.crate_bed (story_disc a b)⟩

theorem rim_fee (a : z x = 0) :
    Price (d.stakeHigh-2*R) (WAction.jet d.crate x - WAction.jet ticks.drum.blank x) := by
  have b := Bed.wall (r:=R) a
  have c := d.shelf.canvas b
  have j : WAction.jet d.bed.g x = _ := c.jet mem_disc_self a
  have k : WAction.jet (d.crate - d.bed.g) x = _ :=
    (WAction.jet_slot x).sub (d.crate_piece.row.token b).nice (Cal.niceM_zoom.mpr ⟨_, c.hol⟩)
  have t := (d.crate_token b).jetFare
  rw [← j, ← k]
  exact ⟨t.val.mono (by linarith only [pos]),
    fun i => (t.first i).mono (by linarith only [pos]), t.second⟩

theorem bed_change (a : x ∈ story) :
    Price (96*d.e/100) (d.bed.g x - nominal.g x) := by
  rw [← sub_add_sub_cancel _ (d.crate x)]
  exact ((d.crate_bed a).sub_symm.mono (by unfold stakeHigh; rarith [d.cash])).add
    (d.crate_station.row.price a)

abbrev traceFee := 96*d.e/100 - 6*R

theorem data_change [Silk.Weave] :
    Price d.traceFee (d.bed.charge - nominal.charge) ∧
    (∀ x, Price d.traceFee (d.bed.ink x - nominal.ink x)) ∧
    ∀ x, Price d.traceFee (d.bed.pot x - nominal.pot x) :=
  Bed.Stock.compare (s:=d.bed) (t:=nominal) rfl rfl d.bed_paid.toGood nominal_good
    (fun _ => d.bed_change)

end Lot

/-!
## Loading the cache

Yang–Mills fields for a launch, parameterized by optical data.
-/

omit [Request] [Design] [Block] in
lemma even_of_sym {α : Type} [Field α] [CharZero α] {m : Sq 4 α} (h : m.IsSymm) : evenM m = m := by
  rw [evenM, h.eq, ← two_smul α, inv_smul_smul₀ (by norm_num : (2:α) ≠ 0)]

lemma through {x} (a : x ∈ aisle) : x ∈ Bed.strip (2*R) :=
  High.mono a (by unfold rent; linarith only [pos])

open Filter in
theorem frequently_aisle [FrameTheory] [ArcTheory] {x} (a : x ∈ aisle) :
    ∀ᶠ y in nhdsZ x, y ∈ aisle :=
  (eventually_high_nhdsZ rent).mono fun _ b => rent_disc a b

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)
variable [Aurora] [Aria.Sound] [Nest] [FrameTheory] [Drums.Theory]
variable (L : Ray.Edit)

/-- Candidate launch seed, given optical fields. -/
def seed : Seed K :=
  { Aria.booth with
    freq := L.freq
    face := L.face
    loft := L.loft
    charge := d.bed.charge
    ink := d.bed.ink
    pot := d.bed.pot
    cloth := d.cachecloth
    send := Nest.seed.send
    recv := Nest.seed.recv }

/-- Candidate cache. -/
def cache : Cache K KC where
  soft := neck.store d.finish.A
  phase := d.lemp
  geom := d.silk
  light := L.light
  coat l := neck.store (fun x i => d.coat l i x)
  cross l := neck.store (d.cross l)

def cachedKit : Kit :=
  ⟨ticks.drum, d.bed.ink, (d.cache L).base⟩

theorem labels [Aria.OK] : d.c.labels (d.seed L).beats = d.grid :=
  congrArg _ Aria.OK.beats

variable {x : KV 4} {l : Label K}
variable [AxK.Theory]

omit [Nest] in
theorem cached_phase (a : x ∈ Heart) (l i) :
    (d.cache L).phase l x i = d.phase l i x :=
  d.lemp_eq l i a

omit [Nest] in
theorem cached_geom (a : x ∈ Heart) (l i) :
    (d.cache L).geom l x i = d.geom l i x :=
  d.silk_eq l i a

omit [Nest] in
theorem cached_ink (a : x ∈ aisle) :
    (d.cachedKit L).ink x = d.finish.ink x :=
  d.bed.ink_eq (through a)

variable [Aria.OK]

omit [Nest] in
theorem cached_dg (hl : l ∈ d.grid.set) (a : x ∈ Heart) (i) :
    (d.cache L).dg l i x = d.dg l i x := by
  rw [Cache.dg, d.cached_phase L a, d.cached_geom L a,
    even_of_sym (d.sym_geom hl _ (heart a))]
  rfl

variable [Spoke] [Tor.Actual] [Nest.OK] [ArcTheory]

theorem cached_g (a : x ∈ Heart) : (d.seed L).g x = d.crate x := by
  change evenM (d.cachecloth x) = _
  rw [d.cache_eq a, even_of_sym (d.sym_crate (heart a))]

variable [Capsule.Fitted]

theorem coat_stored [ElemTheory] :
    StoredOn d.grid.set d.first (2*R) ticks.spacePer (d.cache L).coat :=
  (Bolt.pi fun i => (d.coat_dyed i).toBolt).stored

theorem cross_stored [ElemTheory] :
    StoredOn d.grid.set d.second (2*R) ticks.spacePer (d.cache L).cross :=
  d.cross_dyed.toBolt.stored

theorem cached_leg (hl : l ∈ d.grid.set) (a : x ∈ aisle) (i) :
    (d.cache L).leg l i x = d.leg l i x := by
  have b := floor_rent a
  have e : (d.cache L).coat l x i = d.coat l i x :=
    congrFun (neck.store_eq (fun y i => d.coat l i y) (Bed.center pos (through a))) i
  rw [Cache.leg, d.cached_phase L (story_heart b), e, (d.coat_dyed i).skew_eq hl b]
  rfl

theorem cached_mixed (hl : l ∈ d.grid.set) (a : x ∈ aisle) :
    (d.cache L).mixed l x = d.mixed l x := by
  have b := floor_rent a
  have e : (d.cache L).cross l x = d.cross l x := neck.store_eq _ (Bed.center pos (through a))
  rw [Cache.mixed, d.cached_phase L (story_heart b), d.cached_phase L (story_heart b),
    e, d.cross_dyed.skew_eq hl b]
  rfl

theorem away_wall (a : x ∈ aisle) (hl : l ∈ d.grid.set) {i}
    (b : ¬ Here l i 0.5 x) :
    (d.cache L).leg l i x = 0 ∧ (d.cache L).mixed l x = 0 := by
  rw [d.cached_leg L hl a, d.cached_mixed L hl a]
  exact d.away hl (floor_rent a) b

/-!
## Germs in the aisle

Using the cached fields at the wall.
-/

open Cache (traceZ)

variable [ElemTheory]

theorem leg_sync (a : x ∈ aisle) (hl : l ∈ d.grid.set) (i) :
    Gear.Sync (d.site a).hall ((d.cache L).leg l i) (d.leg l i) :=
  ⟨(frequently_aisle a).mono fun _ b => d.cached_leg L hl b i,
   (d.leg_fee hl a i).holAt⟩

theorem mixed_sync (a : x ∈ aisle) (hl : l ∈ d.grid.set) :
    Gear.Sync (d.site a).hall ((d.cache L).mixed l) (d.mixed l) :=
  ⟨(frequently_aisle a).mono fun _ b => d.cached_mixed L hl b,
   (d.mixed_fee hl a).holAt⟩

variable [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

section
variable [Silk.Ward]
variable (a : z x = 0)
include a

theorem collapse (hl : l ∈ d.grid.set) :
    (d.cache L).collapse (d.seed L) d.c d.r d.k l x = 0 := by
  have e (i) : traceZ ((d.cache L).leg l i) x = traceZ (d.leg l i) x :=
    trace_congr (d.leg_sync L (Bed.wall a) hl i).eq
  rw [Cache.collapse, e, e, d.collapse_leg hl a]
  exact sub_self _

end

variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [GenericTheory] [IntegrationTheory]
variable [Capsule.OK] [DressBasic] [StrandTheory] [WireOK] [WireCore]

theorem cached_base (a : x ∈ aisle) : (d.cache L).base x = d.finish.A x :=
  have e : (d.cache L).soft x = d.finish.A x := neck.store_eq _ (Bed.center pos (through a))
  (congrArg _ e).trans (d.finish_skew (floor_rent a))

theorem soft_stored :
    Stored (0-2*R) (2*R) ticks.spacePer (d.cache L).soft :=
  d.finish_row.stored

section

variable (a : x ∈ aisle)
include a

theorem cache_same : Same (d.site a).hall (d.cachedKit L) d.finish :=
  same (d.finish_step a).end_ok rfl
    ((frequently_aisle a).mono fun _ => d.cached_ink L)
    ((frequently_aisle a).mono fun _ => d.cached_base L)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  (g : Gear B)

theorem cache_mean :
    g.mean (d.c.labels (d.seed L).beats) x (d.cachedKit L) (d.cache L).leg =
      g.mean d.grid x d.finish d.leg := by
  rw [d.labels]
  simpa only [show (d.site a).hall.x = x from rfl] using
    g.mean_congr (μ:=d.grid) (d.cache_same L a)
      (leg:=(d.cache L).leg) (leg':=d.leg) (fun _ => d.leg_sync L a)

variable {Z : Type} [Tint Z B] [Hue B Z]

theorem cache_first (hl : l ∈ d.grid.set) (i) :
    g.first x (d.cachedKit L) ((d.cache L).leg l i) = g.first x d.finish (d.leg l i) := by
  simpa only [show (d.site a).hall.x = x from rfl] using
    g.first_congr (d.cache_same L a) (d.leg_sync L a hl i)

theorem cache_mix [Add Z] (hl : l ∈ d.grid.set) :
    g.mixed x (d.cachedKit L) ((d.cache L).mixed l) ((d.cache L).leg l) =
      g.mixed x d.finish (d.mixed l) (d.leg l) := by
  simpa only [show (d.site a).hall.x = x from rfl] using
    g.mixed_congr (d.cache_same L a) (d.mixed_sync L a hl) (d.leg_sync L a hl)

end

/-!
## Yang–Mills residuals in cache

Cached equations on the aisle.
-/

section

variable (a : x ∈ aisle)
include a

theorem fitMean : Price d.many ((d.cache L).fitMean (d.seed L) d.c x) := by
  change Price _ (fabricGear.mean (d.c.labels (d.seed L).beats) x (d.cachedKit L)
    (d.cache L).leg - (d.seed L).g x)
  rw [d.cache_mean L a, d.cached_g L (story_heart (floor_rent a))]
  exact d.paid_fit a

theorem waveMean : Price d.many ((d.cache L).waveMean (d.seed L) d.c x) := by
  change Price _ (waveGear.mean (d.c.labels (d.seed L).beats) x (d.cachedKit L) (d.cache L).leg)
  rw [d.cache_mean L a]
  exact d.paid_wave a

theorem base_low : Low 0 ((d.seed L).drum.fabric (d.cache L).base x).det := by
  rw [Drum.fabric, d.cached_base L a]
  exact d.finish_play.low a

variable (hl : l ∈ d.grid.set)
include hl

theorem fitLeg (i) : Price d.few ((d.cache L).fitLeg (d.seed L) l i x) := by
  change Price _ (fabricGear.first x (d.cachedKit L) ((d.cache L).leg l i) - (d.cache L).dg l i x)
  rw [d.cache_first L a _ hl, d.cached_dg L hl (story_heart (floor_rent a))]
  exact d.hit_fit hl a i

theorem waveLeg (i) : Price d.few ((d.cache L).waveLeg (d.seed L) l i x) := by
  change Price _ (waveGear.first x (d.cachedKit L) ((d.cache L).leg l i))
  rw [d.cache_first L a _ hl]
  exact d.hit_wave hl a i

theorem waveMixed : Price d.many ((d.cache L).waveMixed (d.seed L) l x) := by
  change Price _ (waveGear.mixed x (d.cachedKit L) ((d.cache L).mixed l) ((d.cache L).leg l))
  rw [d.cache_mix L a _ hl]
  exact d.hit_mixed hl a

end

variable [Silk.Ward] [Silk.Weave] (a : z x = 0)
include a

theorem collapseMean : Price d.many ((d.cache L).collapseMean (d.seed L) d.c x) := by
  have b : x ∈ aisle := Bed.wall a
  have e : traceZ (d.cache L).base x = traceZ d.finish.A x :=
    trace_congr ((frequently_aisle b).mono fun _ => d.cached_base L)
  have t : (∫ᶻ i, Tint.re (traceZ ((d.cache L).mixed i) x) ∂d.grid) = d.extra x :=
    integralZ_congr fun _ hi => congrArg _ (trace_congr (d.mixed_sync L b hi).eq)
  rw [Cache.collapseMean, d.labels]
  rw [e, t]
  exact d.paid_collapse a

end Lot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

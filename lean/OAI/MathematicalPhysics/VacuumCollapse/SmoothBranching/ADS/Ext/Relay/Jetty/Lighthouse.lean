module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.BasinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Voyage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastChorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck

/-!
# Assembling the path geometry

Compare ADS `rgeo`. We derive the criteria for overlaps and for travel to waste.
We count on having all the layers' paths and their
reward regions. The low-level waste geometry for departure near
the short chords is handled separately.

* `badges`: coverage and paths for overlaps, by roles.
* `Morning.purvey`: taps and bank at dawn.
* `renew`: waste bank at renewal.

Then we check dial parameters and locales (using different
measures in world coordinates) to make the actual calls.
The basin thus supplies the stationary paths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false

public section

noncomputable section
open scoped D.Geo.Shore KArith

section

open ZoomCalc Canals Stage Silo D.Geo Zinc

/-! ## Layers and scores -/

variable [Request] [Design] [Forecast]

section

variable [PiecerAll] [Press] [Head] [Harmony]

theorem admit_iff (r : Role) (p : Year.Color × Bool) :
    r.cell p.1 ∈ Press.cells .full ↔ adm r p := by
  rw [Harmony.cells, cell_listed_iff]
  rfl

variable [Zoom]

theorem wing_eq (b : Brochure) (v : K) (r : Role) (p : Year.Color × Bool) :
    (Press.staveK b.print (b.ledger v) .full (r.cell p.1)).wing p.2 = pen b r p v := by
  rw [Harmony.staveK]
  rfl

end

variable [Block]

section

variable [Aperture] [Vista] [Bell] [Rider]

section

variable [PiecerAll] [Grain] [Peaks] [Loom] [Iron]
  [RimPaid] [FlyPaid] [ArcPaid] [BridgePaid] [MatePaid] [WallPaid] [PolePaid]

theorem paid (r : Role) : Paid r := by
  intro _ _ _ _ _ _ p s
  cases r
  · exact RimPaid.paid p s
  · exact FlyPaid.paid p s
  · exact ArcPaid.paid p s
  · exact BridgePaid.paid p s
  · exact MatePaid.paid p s
  · exact WallPaid.paid p s
  · exact PolePaid.paid p s

end

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem main_lane {p : Province} {s : Stagebill} (hp : p.OK) (hs : s.OK p) :
    s.b.hall.lane = .main := by
  rw [hs.edition.hall]
  exact hp.main

end

section

variable [Zoom] [Widget] [Loom] [PiecerAll]

/-- Main-lane footprint decomposition. -/
structure Pharos (b : Brochure) : Prop where
  main : b.hall.lane = .main
  foam : Foamy b
  score (j v) : Gulf.score b j v = Zinc.through (slotK b.print (b.ledger v)) false j

theorem pharos [Grain] [Peaks] [Facia] [HarmonyLoom]
    {b : Brochure} (main : b.hall.lane = .main) (foam : Foamy b) :
    Pharos b where
  main := main
  foam := foam
  score j v := by rw [HarmonyLoom.loom_eq]; rfl

namespace Pharos

variable {b : Brochure} (e : Pharos b)
include e
omit [Block]

theorem through (j v x) :
    b.through j v x = max (sounding b false j x) (Gulf.score b j v x) := by
  rw [Brochure.through, Ticket.through, mergeScore, ite_eq_left e.main]
  by_cases h : j < 3
  · rw [ite_eq_left h, e.score, Zinc.through_small h, max_eq_left
      (le_trans (by norm_num) (e.foam.range false j x).1)]
    rfl
  · rw [ite_eq_right h]
    rfl

theorem mono {j k : ℤ} (le : j ≤ k) (v x) :
    b.through j v x ≤ b.through k v x := by
  rw [e.through, e.through, e.score, e.score]
  exact max_le_max (e.foam.mono false le x) (Zinc.through_mono le)

theorem pay {j v x t} (h : Gulf.Afloat b (sounding b) false j t v x) :
    AtLeast (b.through j v x) t := by
  rw [e.through, AtLeast.max_iff]
  exact h.imp id And.right

theorem gained {j v x} (high : (3 : ℤ) ≤ j) :
    b.through j v x ≤ b.through (j-1) v x ∨
    ∃ X : Token, X.Valid ∧ X.rank = j ∧
      b.through j v x ≤ (slotK b.print (b.ledger v) X).val false x := by
  set t := b.through j v x
  have h : t ≤ b.through j v x := le_rfl
  rw [e.through, le_max_iff, e.score, le_through_iff,
    e.foam.top false (by omega : 2 ≤ j)] at h
  rw [e.through (j-1), le_max_iff, e.score, le_through_iff,
    e.foam.top false (by omega : 2 ≤ j - 1)]
  rcases h with d|⟨p, low|⟨X, hX, hj, paid⟩⟩
  · exact .inl (.inl d)
  · exact .inl (.inr ⟨p, .inl low⟩)
  · by_cases eq : X.rank = j
    · exact .inr ⟨X, hX, eq, paid⟩
    · exact .inl (.inr ⟨p, .inr ⟨X, hX, by omega, paid⟩⟩)

private theorem update (r : Role) (v x) {t : ℝ} (fee : t < 1) :
    AtLeast (b.through r.rank.val v x) t ↔
    AtLeast (b.through ((r.rank.val : ℤ)-1) v x) t ∨
    ∃ i ∈ (Piecer.piece r).slots,
      AtLeast ((slotK b.print (b.ledger v) ⟨r, i⟩).val false x) t := by
  constructor
  · intro h
    have lo := (Token.rank_mem ⟨r, 0⟩).1
    rcases e.gained (v := v) (x := x) lo with p|⟨⟨r', i⟩, valid, hr, val⟩
    · exact .inl (h.mono p)
    · change (r'.rank.val : ℤ) = r.rank.val at hr
      obtain rfl := Role.rank_injective (Fin.ext (by exact_mod_cast hr))
      exact .inr ⟨i, valid, h.mono val⟩
  · rintro (p|⟨i, valid, h⟩)
    · exact p.mono (e.mono (by omega) _ _)
    intro s lt
    rw [e.through, le_max_iff, e.score, le_through_iff]
    have le : K.real s ≤ 20 := (K.real_strictMono.monotone
      (show s ≤ (20 : ℝ) from lt.le.trans (fee.le.trans (by norm_num)))).trans
        (by rw [map_ofNat])
    exact .inr ⟨le, .inr ⟨⟨r, i⟩, valid, le_rfl, h s lt⟩⟩

end Pharos

end

section

variable [Zoom]

omit [Request] [Design] [Forecast] [Block] in
private theorem receipt_empty {R : Node → Node → Prop} {a : ℝ} {h : K}
    {P : Type} {adm : P → Prop} {wing : P → K → Wing K}
    {prior full : Node → K} (le : ∀ x, full x ≤ prior x) :
    Receipt R a h adm wing prior full := by
  intro _ _ _ _ _ _ _ _ demand _ _ fee _ _
  have no x : x ∉ demand := fun i => (fee x i).2 ((fee x i).1.mono (le x))
  have void : ∀ i : ↑(∅ : Finset ℕ), False :=
    fun i => Finset.notMem_empty _ i.property
  refine ⟨∅, fun _ => ∅, ⟨0, 0, ⟨?_, ?_, ?_, ?_, fun x h => (no x h).elim, ?_⟩⟩, ?_⟩ <;>
    exact fun i => (void i).elim

omit [Request] [Design] [Forecast] [Block] in
private theorem durable_mono {R S : Node → Node → Prop} (sub : ∀ x y, S x y → R x y)
    {a : ℝ} {f : Node → K} (d : Durable R a f) :
    Durable S a f where
  lifts := d.lifts
  fixed := fun h => d.fixed (sub _ _ h)
  stable := d.stable

/-! ## Overlap paths -/

variable [Widget] [Loom] [PiecerAll] [Press] [Head] [Harmony] [SolveTheory] [StairTheory]

private theorem badge {b : Brochure} (e : Pharos b)
    (small : b.hall.h ∈ Set.Ioc 0 1) (plan : Gulf.Plan b)
    (paths : ∀ r, pass b r) (j) (high : 3 ≤ j.val) : Badge b j := by
  by_cases found : ∃ r : Role, r.rank = j
  case neg =>
    intro R _ _
    refine receipt_empty ?_
    intro x
    rcases e.gained (v := x.1) (x := x.2) (by exact_mod_cast high : (3 : ℤ) ≤ j.val)
      with p|⟨X, _, eq, _⟩
    · exact p
    · exact (found ⟨X.role, Fin.ext (by exact_mod_cast eq)⟩).elim
  obtain ⟨r, rfl⟩ := found
  obtain ⟨da, gate, dg, visa⟩ := paths r
  let prior := fun x : Node => b.through ((r.rank.val : ℤ)-1) x.1 x.2
  intro R sub keep
  have released (x : Node)
      (h : Gulf.Salvage b ((r.rank.val : ℤ)-1) 10 x.1 x.2) :
      9 ≤ prior x :=
    (map_ofNat K.real 9).symm.trans_le (e.pay
      ((plan.land e.foam).salvage (by omega) ⟨by norm_num, le_rfl⟩ h) 9 (by norm_num))
  let T : Table (Year.Color × Bool) :=
    { R := R
      a := b.slip.x * c 100
      h := b.hall.h
      prior := prior
      full := fun x => b.through r.rank.val x.1 x.2
      slots := (Piecer.piece r).slots
      uses := uses r
      retired := {x | Gulf.Salvage b ((r.rank.val : ℤ)-1) 10 x.1 x.2}
      value := fun i x => (slotK b.print (b.ledger x.1) ⟨r, i⟩).val false x.2
      apron := fun i x => (slotK b.print (b.ledger x.1) ⟨r, i⟩).apron x.2
      gate := gate
      spans := fun p V x => Span (pen b r p x.1) V x.2
      small := small
      keep := keep
      released := released _
      update := fun h => e.update r _ _ h.2
      apron_durable := fun h => durable_mono sub (da _ h)
      gate_durable := fun _ u => durable_mono sub (dg _ u.1)
      valid := visa }
  refine T.receipt (fun _ _ p u => (admit_iff r p).mpr u.1) ?_
  intro p x V _ u
  change Span ((Press.staveK _ _ _ (r.cell p.1)).wing p.2) V x.2
  rwa [wing_eq b x.1 r p]

end

section

variable [PiecerAll] [Press] [Head] [Harmony]
  [Loom] [Facia] [Grain] [Peaks] [HarmonyLoom] [Iron]
  [Aperture] [Vista] [Bell] [Rider]
  [RimPaid] [FlyPaid] [ArcPaid] [BridgePaid] [MatePaid] [WallPaid] [PolePaid]

theorem badges [SolveTheory] [StairTheory] [Gulf.Channel] : BadgeTheory where
  badge hp hb foam := by
    have hs : (Stagebill.mk _ _ _).OK _ := hb
    apply badge (pharos (main_lane hp hs) foam) _ (Gulf.Channel.plan hp hs)
    · exact fun r => (paid r hp hs).1
    · rw [hb.hall]
      exact ⟨hp.conditions.coins.h.pos, hp.conditions.h_le_s.trans hp.conditions.s_le_one⟩

end

/-! ## Preparing the waste routes at dawn -/

open Ultra AxK

variable [PiecerAll] [Loom] [Peaks] [Grain] [Facia] [Widget]

namespace Pharos

variable {b : Brochure} (e : Pharos b)
include e

theorem slice [AxK.Theory] (safe : Wallet.FrameSafe b) (still : Wallet.Still b) (j : ℤ) (v w : K) :
    b.through j v = b.through j w := by
  funext x
  rw [e.through, e.through]
  congr 1
  have g := (safe.echo (still.tick w v 0) x).through j
  rwa [shiftT_zero] at g

theorem mild (safe : Wallet.FrameSafe b) (still : Wallet.Still b)
    (flip : b.hall.ann.orient = -1)
    (j : ℤ) (hj : j ≤ 8) :
    Mild (b.through j 0) := by
  constructor
  · simp only [show b.through j 0 = _ from funext (e.through j 0)]
    exact (e.foam.lifts false j).max
      ((safe.lifts.through j).comp ((LiftsOn.const (0 : K)).pair LiftsOn.id) (Set.mapsTo_univ ..))
  · intro x t
    rw [e.through, e.through, e.foam.time]
    exact congrArg _ ((safe.echo (still.tick 0 0 t) x).through j)
  · intro z x
    rw [e.through, e.through, e.foam.rot]
    exact congrArg _ ((safe.rot still 0 z x).through hj)
  · intro x
    rw [e.through, e.through, e.foam.rev flip]
    exact congrArg _ ((safe.rev still 0 x).through hj)

omit [Peaks] [Grain] [Facia] in
theorem through_low (shore : Shore b) {x i} (h : 0 ≤ i)
    (low : b.hall.level x ∈ Set.Icc
      (-0.2 * b.slip.dial.Ldiam) (0.75 * b.slip.dial.Ldiam))
    (a : b.slip.dial.Admit b.hall.ann 220 x) :
    18 ≤ b.through i 0 x := by
  have solid := shore.rich.rich (k := .low) (by intro h; cases h)
    h low.1 low.2 (by norm_num [Row.rung]; exact a)
  rw [e.through, solid]
  exact le_trans (by norm_num) (le_max_left ..)

omit [Peaks] [Grain] [Facia] in
theorem through_high (shore : Shore b) {x i} (h : 2 ≤ i)
    (low : b.hall.level x ∈ Set.Icc
      (-0.2 * b.slip.dial.Ldiam) (0.75 * b.slip.dial.Hdiam))
    (a : b.slip.dial.Admit b.hall.ann 370 x) :
    18 ≤ b.through i 0 x := by
  have solid := shore.rich.rich (k := .high) (by intro h; cases h)
    h low.1 low.2 (by norm_num [Row.rung]; exact a)
  rw [e.through, solid]
  exact le_trans (by norm_num) (le_max_left ..)

end Pharos

open Room Room.Station Lantern

variable [Iron] [Backdrop] [Vista]

/-- Inputs to the routing at dawn. -/
structure Morning (c : Coupon) where
  beacon : Pharos c.y
  shore : Shore c.y
  safe : Wallet.FrameSafe c.y
  still : Wallet.Still c.y
  guards : Guards c
  sparks (v : K) (r : Role) : r.rank ≤ 8 → Sparks c v r
  lamp : Lantern c.y.hall c.y.slip.dial (K.of Station.clearance) (fun j => c.y.through j 0)
  spec : lamp.p = Zinc.p
  crest : lamp.crest = Wallet.peak
  stores : Stores c.y.hall dawnGround
  short (k : Row) : 2 * k.diam c.y.slip.dial ≤ c.y.hall.d ^ s 630
  fee (x) :
    cube x (K.sqrt (K.of Station.clearance)) ⊆ disc (c.y.slip.x / c.y.slip.page.v 244.25) x
  time : c.y.hall.h = K.of h
  unit : c.y.hall.s = pipe.s
  pipe_ok : pipe.Sound

namespace Morning

variable {c : Coupon} (a : Morning c)
include a

theorem crest_eq {x} (rad : 2 ≤ srad x) :
    a.lamp.crest x = Peaks.peakK (sdir x 2) := by
  rw [a.crest, Wallet.peak, max_eq_right (show 2 ≤ Hall.radius x from rad),
    div_eq_inv_mul]
  rfl

variable [AxK.Theory]

private theorem allowed {upper} (u : Height c.y upper) : a.lamp.Allowed upper := by
  intro x hx belt
  have big : 2 ≤ srad x := by kshore [belt]
  have p0 := a.lamp.l.half.1.trans_le a.lamp.grain.1
  rcases u x hx with low|high
  · left
    have rad : 0 < srad x := by kshore [big]
    have near := low (0.626^2) (by norm_num)
    change _ / Zinc.p^2 ≤ _ at near
    rw [← a.spec, div_le_iff₀ (sq_pos_of_pos p0)] at near
    have dir : sdir x 2 * srad x = x 3 := by
      change ((srad x)⁻¹ * x 3) * srad x = x 3
      rw [mul_right_comm, inv_mul_cancel₀ rad.ne', one_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) p0.le) rad.le)
    kshore [near * sq_nonneg (srad x), srad_sq' x,
      show (sdir x 2 * srad x)^2 = (x 3)^2 by rw [dir]]
  · right
    rw [a.crest_eq big]
    exact sub_le_comm.mp high

omit [AxK.Theory] in
private theorem face {upper x}
    (far : c.y.hall.d ^ s 630 ≤ c.y.hall.level x) (off : c.y.hall.off x ≤ 0.8)
    (score : (c.y.atlas 0).through 8 x ≤ 17.5) :
    x ∈ Face c.y upper 9 := by
  have pos := pow_pos a.lamp.l.half.1 (s 630)
  refine Or.inr ⟨off, by kshore [far, pos, a.lamp.diam_pos], Or.inl ?_⟩
  change c.y.through 8 0 x ≤ 17.5
  rw [a.beacon.through]
  refine max_le (le_of_not_gt fun hi => ?_) score
  have hit : Reached (sounding c.y) false 8 10 x :=
    AtLeast.of_le (by kshore [hi])
  obtain ⟨k, beach⟩ := a.shore.foam.split ⟨by norm_num, le_rfl⟩ hit
  have upper : c.y.hall.level x ≤ _ := beach.upper
  kshore [upper, a.short k, pos, far]

private theorem reward {X v x} {j : ℤ} (valid : Token.Valid X) (rank : X.rank ≤ j)
    (h : 19 ≤ value c X false false (v, x)) :
    18 ≤ c.y.through j 0 x := by
  rw [a.beacon.slice a.safe a.still j 0 v, a.beacon.through, a.beacon.score]
  apply le_trans _ (le_max_right ..)
  exact le_through_iff.mpr ⟨by norm_num,
    Or.inr ⟨X, valid, rank, le_trans (by norm_num) h⟩⟩

omit [AxK.Theory] in
private theorem shell {X v x} (valid : Token.Valid X)
    (h : 19 ≤ value c X false false (v, x)) :
    |srad x - 3| ≤ 0.01 := by
  have near : c.y.hall.R x ∈ Set.Icc 0.001 0.8 :=
    (a.guards.located valid false false (v, x) (Or.inl (le_trans (by norm_num) h))).annulus
  kshore [near * a.lamp.l.s_pos, a.lamp.l.thin.2, a.lamp.l.radius_eq x]

variable [GenericAPI.SizeTheory]

private theorem safe_zone {v x} {i : ℕ} {j : ℤ} (le : i ≤ j)
    (z : x ∈ (dawnCourse c v).zone i) :
    (a.lamp.v j).clear x := by
  obtain ⟨X, valid, rank, level, lat, high, score⟩ := z
  have rad := a.shell valid (score x mem_disc_self)
  apply a.lamp.jewel _ level rad
  · rwa [a.spec]
  · rwa [a.crest_eq (by kshore [rad])]
  exact fun y hy => a.reward valid (rank.trans_le le) (score y (a.fee x hy))

variable [StairTheory]

/-- Spend a path through earlier ranks for entry at stage `j`. -/
private theorem spend {v x} (j : Year.Rank) (hj : j.val ∈ Set.Icc 3 9)
    (p : x ∈ (dawnCourse c v).before j.val) :
    x ∈ served (a.lamp.v (prev j)) := by
  obtain ⟨lo, hi⟩ := hj
  refine ⟨_, Voyage.descend _ rfl (hi.trans (by decide)) ?_ ?_ p⟩
  · exact fun z h => a.lamp.dock_high _ (by unfold prev; omega) h.1 h.2
  · exact fun i ij _ z => a.safe_zone (by unfold prev; omega) z

private theorem exit : strip pipe ⊆ served (a.lamp.v (prev 9)) := by
  rintro x ⟨⟨low, narrow⟩, wide⟩
  have r : |c.y.hall.R x - 0.116| ≤ 0.222 * ep := by
    rw [r_eq, a.unit]
    exact low
  have e := (a.sparks 0 .wall (by decide)).exit rfl x r wide narrow
  exact a.spend 9 ⟨by decide, by decide⟩
    (Or.inr ⟨8, by decide, e⟩)

/-- Bring a short-chord taper point to waste. -/
private theorem short_taper {j : Year.Rank} {k : Row} {w : Wing K}
    (tier : k.tier = j.val) (main : k ≠ .lip)
    (h : Tide c.y.hall.ann c.y.slip.dial (sounding c.y) k false w)
    {b} (light : 0 < w.chart.light b) (shine : 0 < w.shine b.1) (endp : w.canvas b ≤ 0.94) :
    w.chart.pos b ∈ served (a.lamp.v (prev j)) := by
  obtain ⟨low, high⟩ := h.taper light shine (ne_of_lt (endp.trans_lt (by norm_num)))
  by_cases p : k = .low
  · subst k
    have neg : c.y.hall.level (w.chart.pos b) ≤ -0.09 * c.y.slip.dial.Ldiam := low rfl
    exact ⟨_, a.lamp.main_home _ (by kshore [neg, a.lamp.diam_pos])⟩
  have kind : k = .out ∨ k = .high := by
    cases k
    · exact (main rfl).elim
    · exact (p rfl).elim
    · exact .inl rfl
    · exact .inr rfl
  have pos : 0 < k.tier := by rcases kind with rfl|rfl <;> decide
  have splash := h.lamp ⟨b, light, rfl⟩
  have rung : (270 : K) ≤ k.rung := by rcases kind with rfl|rfl <;> norm_num [Row.rung]
  have cut : shoal c.y.slip.dial k false = 1e-20 * c.y.slip.dial.Ldiam := by simp [shoal]
  refine ⟨_, a.lamp.dock_low _ (by unfold prev; omega) ?_ (a.lamp.widen rung splash.admit)⟩
  change c.y.hall.ann.level (w.chart.pos b) ∈ _
  kshore [splash.positive pos, high pos, cut, a.lamp.diam_pos]

variable [Press] [Head] [Harmony] [T.Disk.Engine]

private theorem tapers (j : Year.Rank) :
    Taper c.y j ⊆ served (a.lamp.v (prev j)) := by
  rintro x ⟨i, ok, rfl, early, main, e, v, b, h⟩
  by_cases low : i.rank.val < 3
  · have inner : sector .main i = .inner := sector_inner.mpr low
    have tide := a.shore.tide i ((mem_cells_inner inner).mp ok).1 e
    rw [Brochure.stave, Ticket.stave, a.beacon.main, inner] at h
    obtain ⟨rfl, l, s, -, endp⟩ := h
    exact a.short_taper (tier_row i (by omega)) main tide l s endp
  have relay : sector .main i = .relay := sector_relay.mpr ⟨not_lt.mp low, rfl⟩
  have ok := (mem_cells_relay relay).mp ok
  rw [Harmony.cells] at ok
  obtain ⟨r, m, adm, rfl⟩ := listed_iff.mp ok
  have g := a.sparks v r early
  have eq : (c.y.stave .full (r.cell m) v).wing e = pen c.y r (m, e) v := by
    rw [Brochure.stave, Ticket.stave, a.beacon.main, relay]
    exact wing_eq c.y v r (m, e)
  rw [eq] at h
  obtain ⟨rfl, l, s, d, endp⟩ := h
  refine a.spend _ ?_ (g.taper (m, e) adm b l s d endp)
  exact ⟨not_lt.mp low, (Fin.le_def.mp early).trans (by decide)⟩

/-- Dawn commitment and bank. -/
theorem purvey [D.VisorTheory] {upper} (u : Height c.y upper) :
    Purvey c.y upper where
  bank := a.lamp.bank (a.allowed u) a.time a.stores a.pipe_ok
    (fun j _ => a.tapers j) a.exit
  face := a.face

end Morning

end

/-! ## The scores for renewal

We continue with the assembly of the layers, now for renewal.

* The renewal (`treat`) score gives a simple shape with inner,
  satellite and radial channels as well as the lanes from
  the sleeves.
* To get out at a lane, march using a sleeve's own paths.
  Clearance for these paths comes from depth tests at any bad
  point, via charts reusable on a surrounding box.
* At corners or near-corners, the entry vector of one patch
  works in the other patches. There is a subtlety about the
  radial channel: we show that in case of contact, the only
  involved sleeves can be from the wall, and on the appropriate
  side of its slab for stepping outwards.
-/

section

open ZoomCalc Silo Zinc Canals AxK Set

private theorem rank_small {X : Token} (h : X.rank ≤ 8) : X.role.rank.val < 9 :=
  Nat.lt_succ_of_le (by exact_mod_cast h)

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
  [Facia] [Loom]

section

variable [Zoom]

set_option genSizeOf false in
set_option genInjectivity false in
/-- Assumptions for a renewal voyage. -/
structure Inspector (c : Coupon) (θ : K) : Prop where
  l : Locale c.y.hall θ
  breadth : 20 * bulge c.y.hall ≤ wide c.y.hall
  calm {x y} : Cart.size (y-x) ≤ 10 * step θ →
    |c.y.hall.level y - c.y.hall.level x| ≤ 0.01 * bulge c.y.hall ∧
    |c.y.hall.off y - c.y.hall.off x| ≤ 0.01
  width : c.y.slip.width.wide ∈ Ioc 0 c.y.hall.d
  tiny : c.y.hall.d ≤ 1e-9
  blade (x) : |c.y.hall.R x - cut x| ≤ 100*c.y.hall.d →
    roof c.y.hall x ∧ (u x ≤ 0.30 →
      c.y.hall.R x ∈ Icc (0.116 - 0.33 * ep) (0.116 - 0.31 * ep))
  profile : Wallet.Profile c.y cut
  score : Wallet.reliefX c.y 0 =
    Zinc.treat c.y.hall c.y.slip.width.wide
      (atlas c.y.hall c.y.slip.width.wide (fun X => sleeve c X false 0) cut)
  rich : Rich c
  cargo (r) : Unloads c r

/-- Work at a fixed fee. -/
structure Patrol (c : Coupon) (θ : K) extends Inspector c θ where
  a : K
  fee : a ∈ Icc 7.8 8.5

namespace Patrol

variable {c : Coupon} {θ : K} (q : Patrol c θ)

local notation "g" => c.y.hall
local notation "δ" => c.y.slip.width.wide
local notation "V" => Wallet.reliefX c.y 0

def bump : K := (20 + q.a) * δ
def floor (x : KV 4) : K := cut x + q.bump
def A : K := q.a / 0.7
def height : K := 50 + q.A

theorem A_mem : q.A ∈ Icc 10 12.5 := by unfold A; kshore [q.fee]
theorem height_mem : q.height ∈ heights := by
  unfold height heights; kshore [q.A_mem]

theorem bump_mem : q.bump ∈ Icc 0 (30 * (g).d) := by
  unfold bump
  kshore [q.fee * (show δ ∈ Icc 0 (g).d from ⟨q.width.1.le, q.width.2⟩)]

theorem small : q.bump ∈ Icc 0 0.001 := by kshore [q.bump_mem, q.tiny]

variable {x : KV 4}

local notation "total" => through (fun X => sleeve c X false 0) false 8

def lane (x : KV 4) : Prop :=
  ∃ X : Token, X.Valid ∧ X.rank ≤ 8 ∧ q.A ≤ value c X false false (0, x)

include q

private theorem score_eq (x : KV 4) :
    V x = clip (max (((g).off x - 0.5) / δ - 20)
      (min
        (clip (max (max (loosen (total x)) (water g x))
          (((g).R x - cut x) / δ - 20)))
        ((3.32 - srad x) / δ - 20))) := by
  rw [q.score]
  rfl

private theorem strict (x) :
    q.a < V x ↔ q.bump < (g).off x - 0.5 ∨
      (((q.a < loosen (total x) ∨ q.a < water g x) ∨
          q.bump < (g).R x - cut x) ∧ q.bump < 3.32 - srad x) := by
  have shrink (z : K) : q.a < clip z ↔ q.a < z := by
    rw [clip, lt_min_iff, lt_max_iff, and_iff_right (by kshore [q.fee]),
      or_iff_right (by kshore [q.fee])]
  have shift (z : K) : q.a < z / δ - 20 ↔ q.bump < z := by
    rw [lt_sub_iff_add_lt', lt_div_iff₀ q.width.1, bump]
  rw [q.score_eq, shrink, lt_max_iff, lt_min_iff, shrink, lt_max_iff, lt_max_iff,
    shift, shift, shift]

private theorem weak (x) :
    q.a ≤ V x ↔ q.bump ≤ (g).off x - 0.5 ∨
      (((q.a ≤ loosen (total x) ∨ q.a ≤ water g x) ∨
          q.bump ≤ (g).R x - cut x) ∧ q.bump ≤ 3.32 - srad x) := by
  have shrink (z : K) : q.a ≤ clip z ↔ q.a ≤ z := by
    rw [clip, le_min_iff, le_max_iff, and_iff_right (by kshore [q.fee]),
      or_iff_right (by kshore [q.fee])]
  have shift (z : K) : q.a ≤ z / δ - 20 ↔ q.bump ≤ z := by
    rw [le_sub_iff_add_le', le_div_iff₀ q.width.1, bump]
  rw [q.score_eq, shrink, le_max_iff, le_min_iff, shrink, le_max_iff, le_max_iff,
    shift, shift, shift]

theorem lane_position (h : q.lane x) :
    |srad x - 3| ≤ 0.1 ∧ (g).off x ≤ 0.1 := by
  obtain ⟨X, valid, _, high⟩ := h
  have s : Settled g X x := q.rich.located valid false false (0, x)
    (Or.inl (le_trans (by kshore [q.A_mem]) high))
  kshore [s.annulus * q.l.s_pos, q.l.thin.2, q.l.radius_eq x, s.off]

private theorem active {X : Token} (valid : X.Valid) (rank : X.rank ≤ 8)
    (h : q.A < value c X false false (0, x)) :
    q.a < V x := by
  have near := q.lane_position ⟨X, valid, rank, h.le⟩
  have paid : q.A < total x := by
    by_contra! low
    rcases through_le_iff.mp low with high|⟨_, u⟩
    · kshore [q.A_mem, high]
    · exact h.not_ge (u X valid rank)
  apply (q.strict x).mpr
  refine .inr ⟨.inl (.inl ?_), by kshore [near.1, q.small]⟩
  unfold A at paid
  rw [loosen, lt_min_iff]
  kshore [paid, q.fee]

theorem bulge_pos : 0 < bulge g := pow_pos q.l.half.1 _

private theorem inner (h : (g).level x ≤ 1.5 * bulge g) : q.a < V x := by
  by_cases w : 0.97 * bulge g ≤ (g).level x
  · obtain ⟨X, valid, high, rank⟩ := q.rich.belt false false (0, x)
      ⟨w, show (g).level x ≤ 2*bulge g by kshore [h, q.bulge_pos]⟩
    exact q.active valid (rank.trans (by decide)) (lt_of_lt_of_le (by kshore [q.A_mem]) high)
  apply (q.strict x).mpr
  have near := q.l.close_shell
    (q.l.main (x := x) (by kshore [h, q.breadth, q.bulge_pos]))
  refine .inr ⟨.inl (.inr ?_), by kshore [near, q.small]⟩
  change q.a < 1000 * ((bulge g - (g).level x) / bulge g)
  rw [← mul_div_assoc, lt_div_iff₀ q.bulge_pos]
  kshore [w, q.fee * q.bulge_pos]

private def reef : Reef g θ where
  l := q.l
  water := {x | q.a < V x}
  shore := {x | q.a ≤ V x}
  lanes := {x | q.lane x}
  floor := q.floor
  hi := 3.32 - q.bump
  τ := q.bump + 0.5
  breadth := q.breadth
  calm := q.calm
  floor_range x := by unfold floor; kshore [q.small, q.profile.range x]
  floor_lip x y := by
    rw [floor, floor, add_sub_add_right_eq_sub]
    exact q.profile.lip x y
  hi_range := by kshore [q.small]
  offset := by kshore [q.small]
  inner := q.inner
  outlying h := (q.strict _).mpr (.inl (lt_sub_iff_add_lt.mpr h))
  enter a b := (q.strict _).mpr (.inr ⟨.inr (lt_sub_iff_add_lt'.mpr a), lt_sub_comm.mp b⟩)
  position h := q.lane_position h
  shape {x} h := by
    rcases (q.weak x).mp h with sat|⟨inner, hi⟩
    · exact .inl (le_sub_iff_add_le.mp sat)
    right
    rcases inner with (active|low)|high
    · have score : q.A ≤ total x := by
        rw [loosen, le_min_iff] at active
        unfold A; kshore [active]
      rcases (le_through_iff.mp score).2 with no|lane
      · exfalso; kshore [q.A_mem, no]
      · exact .inr (.inr lane)
    · left
      change q.a ≤ 1000 * ((bulge g - (g).level x) / bulge g) at low
      rw [← mul_div_assoc, le_div_iff₀ q.bulge_pos] at low
      kshore [q.fee * q.bulge_pos, low]
    · exact .inr (.inl ⟨le_sub_iff_add_le'.mp high, le_sub_comm.mp hi⟩)

/-! ## Nearby anchors

For witnessing credit, place the anchor at the bad point, so
that a depth test applies already at the marked point. No
coherence of depths between different anchors is needed.
-/

variable {z : KV 4} {X : Token}

private abbrev course := returnCourse c 0 q.A (step θ ^ 2)

private theorem colony {r : Role} (rank : (r.rank.val : ℤ) ≤ 8) :
    Colony c 0 q.A (step θ ^ 2) r :=
  ((q.cargo r).2 (show r.rank.val ≤ 8 by exact_mod_cast rank)).1 0 q.A _ q.A_mem
    ⟨q.l.token_pos, q.l.token_small⟩

local notation "P" => probe 0

private def f (X : Token) (z x : KV 4) : K :=
  (reply c X (P z)).Z false q.height (0, x)

private theorem slope (X : Token) (z x w : KV 4) :
    difZ (q.f X z) x w = (reply c X (P z)).slope false q.height (0, x) w := by
  have ray (t : K) : ((0:K), x) + t • ((0:K), w) = (0, x+t•w) :=
    Prod.ext (show (0:K) + t • (0:K) = 0 by simp) rfl
  have eq : HasDifZ (q.f X z) x w = HasDifZ ((reply c X (P z)).Z false q.height) (0, x) (0, w) := by
    funext b
    simp only [HasDifZ, f, ray]
  unfold Reply.slope difZ
  rw [eq]
  rfl

omit q [PiecerAll] [Iron] [Facia] [Loom] in
private theorem probe_domain (h : far g z) :
    Domain c (P z) :=
  ⟨⟨(by decide : (3 : ℤ) ≤ 8), (by decide : (8 : ℤ) ≤ 9)⟩, .inl h,
    (fun h => by cases h), fun h => by cases h⟩

omit q [Facia] [Loom] in
private theorem probe_far (d : Due c (P z) X) : far g z :=
  (d.anchor.far).resolve_right fun h => by cases h.1

omit q [Facia] [Loom] in
private theorem probe_nudge (d : Due c (P z) X) (h : x ∈ ward g z) :
    (0, x) ∈ nudge g (P z) :=
  .inr (.inl ⟨probe_far d, h⟩)

private theorem current (d : Due c (P z) X) :
    Current c X (P z) (reply c X (P z)) :=
  (q.rich.slot d.valid).current d

private theorem corner (d : Due c (P z) X) :
    CurrentCorner g (P z) (reply c X (P z)) :=
  (q.rich.slot d.valid).corner d ⟨rfl, rfl⟩

private theorem clip_z (d : Due c (P z) X) (h : x ∈ ward g z) :
    (q.A ≤ value c X false false (0, x) → 0 ≤ q.f X z x) ∧
      (0 < q.f X z x → q.A < value c X false false (0, x)) := by
  have near := probe_nudge d h
  have cost := (q.current d).value false false (fun h => by cases h) near
  let r := reply c X (P z)
  have eq : value c X false false (0, x) =
      min 30 (max (-70) (r.D false (0, x) / r.E false (0, x) - 50)) :=
    (mem_nhdsZ.mp cost).mem
  have pos := (q.current d).pos false near
  rw [eq, le_min_iff, le_max_iff, lt_min_iff, lt_max_iff, le_sub_iff_add_le',
    lt_sub_iff_add_lt', le_div_iff₀ pos, lt_div_iff₀ pos, f, Reply.Z, height,
    sub_nonneg, sub_pos]
  exact ⟨fun h => h.2.resolve_left (by kshore [q.A_mem]), fun h => ⟨by kshore [q.A_mem], .inr h⟩⟩

private theorem stroke_le : stroke g ≤ bite g :=
  pow_le_pow_of_le_one q.l.half.1.le (q.l.half.2.trans (by norm_num))
    ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))

private theorem patch [ArcTheory] (d : Due c (P z) X) :
    q.reef.Patch q.course z (q.f X z) where
  chart := by
    have h := q.current d
    constructor
    · exact ((h.depth_lift false).sub ((LiftsOn.const q.height).mul (h.retreat_lift false))).comp
        ((LiftsOn.const 0).pair LiftsOn.id) (fun _ i => probe_nudge d i)
    · intro x i
      have n := probe_nudge d i
      exact ((h.depth false n).sub ((HolAt.const q.height).mul (h.retreat false n))).comp
        ((HolAt.const 0).pair HolAt.id)
    · intro x i w hw
      rw [q.slope]
      exact le_trans (le_trans (le_abs_self _) ((q.corner d).lip false q.height_mem ⟨rfl, i⟩ hw))
        (inv_anti₀ q.l.stroke_pos q.stroke_le)
  openSea _ i high := q.active d.valid d.rank ((q.clip_z d i).2 high)
  claim _ i high := .inr ⟨_, rank_small d.rank, (q.colony d.rank).coated rfl
    ⟨probe_far d, d, i⟩ high⟩

private theorem high_lane (valid : X.Valid) (rank : X.rank ≤ 8)
    (hi : 19 ≤ value c X false false (0, x)) :
    x ∈ q.reef.water :=
  q.active valid rank (by kshore [hi, q.A_mem])

private abbrev ask (z : KV 4) (H : Bool := false) : Query :=
  { P z with high := H }

private theorem anchor {H : Bool}
    (bad : z ∉ q.reef.water) (domain : Domain c (ask z H)) :
    Anchor c (ask z H) :=
  ⟨domain, fun valid rank solid => bad
    (q.high_lane valid rank ((q.rich.slot valid).solid domain rank solid))⟩

private theorem due {H : Bool} (far : far g z) (anchor : Anchor c (ask z H))
    (near : x ∈ ward g z)
    (valid : X.Valid) (rank : X.rank ≤ 8) (hi : q.A ≤ value c X false false (0, x)) :
    Due c (ask z H) X :=
  ⟨valid, rank, anchor,
    ⟨(0, x), .inr (.inl ⟨far, near⟩), false,
      .inl ⟨false, (fun h => by cases h), le_trans (by kshore [q.A_mem]) hi⟩⟩⟩

private theorem plan [ArcTheory] : q.reef.RoutePlan q.course where
  same := rfl
  land x low :=
    le_trans (show (g).level x ≤ 1.1 * bulge g from low) (by kshore [q.bulge_pos])
  paid z bad high i small x lane near := by
    have far : far g z :=
      show bulge g ≤ _ by kshore [high, q.bulge_pos]
    have anc := q.anchor (H := false) bad (probe_domain far)
    obtain ⟨X, valid, rank, score, p⟩ := lane
    have d := q.due far anc near valid
      (by have eq : X.rank = i := rank; omega) score
    exact ⟨_, q.patch d, p z ⟨far, d, near⟩⟩

/-! ## Common entry and corners -/

private theorem close (h : Cart.size (x-z) ≤ 4 * step θ) :
    x ∈ ward g z :=
  le_trans (le_trans h (by kshore [q.l.step_pos])) q.l.ward_size

variable [GenericAPI.SizeTheory] [ArcTheory] [IntegrationTheory] [StairTheory]

private theorem works (d : Due c (P z) X)
    (high : q.A ≤ value c X false false (0, x))
    (near : Cart.size (x-z) ≤ 4 * step θ)
    {w : KV 4} (small : Cart.size w ≤ 1)
    (slope : ∀ y ∈ ward g z, bite g ≤ (reply c X (P z)).slope false q.height (0, y) w) :
    q.reef.v.Works x (step θ • w) := by
  refine (q.patch d).works q.plan near
    ((q.clip_z d (q.close near)).1 high) small (fun y hy => ?_)
  rw [q.slope]
  exact q.stroke_le.trans (slope y hy)

private theorem repair (far : far g z) (anc : Anchor c (ask z)) :
    ∃ e, ∀ y, q.lane y → Cart.size (y-z) ≤ 4 * step θ → q.reef.v.Works y e := by
  by_cases found : ∃ X, Due c (P z) X
  case neg =>
    refine ⟨0, ?_⟩
    rintro y ⟨Y, valid, rank, high⟩ near
    exact (found ⟨_, q.due far anc (q.close near) valid rank high⟩).elim
  obtain ⟨X, d⟩ := found
  obtain ⟨w, test, small, slope⟩ := (q.corner d).trial
  refine ⟨step θ • w, ?_⟩
  rintro y ⟨Y, valid, rank, high⟩ near
  have d' := q.due far anc (q.close near) valid rank high
  apply q.works d' high near small
  intro y hy
  by_cases eq : X = Y
  · exact eq ▸ slope false _ q.height_mem _ ⟨rfl, hy⟩
  exact ((q.rich.pair d.valid valid eq).cross d d').corner false ⟨rfl, rfl⟩ test
    q.height_mem ⟨rfl, hy⟩

private theorem entry (lane : q.lane x) (far : far g x) :
    q.reef.v.entry x := by
  have domain := probe_domain (c := c) far
  by_cases solid : ∃ X : Token, X.Valid ∧ X.rank ≤ 8 ∧ (Iron.get c X).solid (P x)
  · obtain ⟨X, valid, rank, h⟩ := solid
    exact (q.plan.home (.inr ⟨_, rank_small rank,
      (q.colony rank).landed rfl valid far domain h⟩)).entry
  obtain ⟨_, e⟩ := q.repair far ⟨domain, fun valid rank h => solid ⟨_, valid, rank, h⟩⟩
  exact (e x lane (by rw [sub_self, Cart.size_zero]; kshore [q.l.step_pos])).entry

private theorem seam (bad : z ∉ q.reef.water) (far : far g z)
    (edge : |(g).R z - q.floor z| ≤ (g).d ^ s 680)
    (lane : q.lane x)
    (near : Cart.size (x-z) ≤ 4 * step θ) :
    q.reef.v.Works x (step θ • dr z) := by
  have d : (g).d ^ s 680 ≤ (g).d :=
    pow_le_of_le_one q.l.half.1.le (q.l.half.2.trans (by norm_num))
      (s_pos (by decide)).ne'
  have cut : |(g).R z - cut z| ≤ 100 * (g).d := by
    unfold floor at edge; kshore [edge, d, q.bump_mem, q.l.half.1]
  obtain ⟨roof, level⟩ := q.blade z cut
  have low : u z ≤ 0.30 := by
    obtain ⟨X, valid, high, pay⟩ := q.rich.roof (x := (0, z)) roof false false
    exact le_of_not_ge fun w => bad (q.high_lane valid (pay w) high)
  have rad : (g).R z ∈ Icc 0 1 := by
    kshore [cut, q.profile.range z, q.tiny]
  have polar : polar z := by
    change |srad z - 3| ≤ _ ∧ _
    kshore [rad * q.l.s_pos, q.l.radius_eq z, q.l.thin.2, low]
  obtain ⟨X, valid, rank, high⟩ := lane
  have domain : Domain c (ask z true) :=
    ⟨(probe_domain (c := c) far).rank, .inl far, fun _ => .inr ⟨le_rfl, polar⟩,
      fun h => by cases h⟩
  have above := q.due far (q.anchor bad domain) (q.close near) valid rank high
  have wall : X.role = .wall := by
    refine (((q.rich.slot valid).high above rfl).polar_only polar).resolve_right (fun h => ?_)
    rw [Token.rank, h] at rank
    exact (by decide : ¬ (9:ℤ) ≤ 8) rank
  have below := q.due far (q.anchor (H := false) bad (probe_domain far))
    (q.close near) valid rank high
  apply q.works below high near (Compass.dr_size z)
  have eq : dr z = Room.Zones.ray z := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change 0 = (srad z)⁻¹ • (0:K)
    rw [smul_zero]
  rw [eq]
  exact (q.colony rank).radial wall X z below rfl (level low) low

private theorem rows : q.reef.Rows where
  entry lane f := q.entry lane (by
    change bulge g ≤ _; kshore [f, q.bulge_pos])
  repair {z} bad f :=
    have far : far g z := by change bulge g ≤ _; kshore [f, q.bulge_pos]
    q.repair far (q.anchor bad (probe_domain far))
  seam bad f edge _ lane near :=
    q.seam bad (by change bulge g ≤ _; kshore [f, q.bulge_pos]) edge lane near

end Patrol

end

/-! ## Renewal bank -/

open Room.Station Stage Stage.Scenario

variable [Backdrop] [Vista] [Script] [Bell] [AlmanacTables]
  [Zoom] [Desk] [Desk.Compact] [Scenario]
  [AxK.Theory] [GenericAPI.SizeTheory] [ArcTheory] [IntegrationTheory] [StairTheory]

/-- Paths for renewal. -/
theorem renew {c : Coupon}
    (main : lane = Lane.main) (q : Inspector c (K.of worldClearance))
    (safe : Wallet.FrameSafe c.y) (still : Wallet.Still c.y)
    (stores : Stores c.y.hall point.ground)
    (time : c.y.hall.h = ground.h)
    (width : Wallet.awl c.y = renewal.first) :
    BandBond (c.y.treat 0) := by
  refine year_bond (f := Wallet.reliefX c.y 0) main ?_ ?_ ?_ stores.region ?_ ?_
  · exact
      { lifts := safe.lifts.treat.comp
          ((LiftsOn.const 0).pair LiftsOn.id) (mapsTo_univ ..)
        time := fun x t => (safe.echo (still.tick _ _ t) x).treat
        axial := fun z x => (safe.rot still _ z x).treat
        turn := fun x => (safe.rev still _ x).treat }
  · let p : Patrol _ _ := ⟨q, K.real 7.8, by kshore⟩
    exact fun _ h => p.reef.shell h.le
  · intro a ha b _ ab x hx y hy
    have r : Wallet.rock c.y (Wallet.awl c.y) (0, x) (0, y) :=
      .inr ⟨rfl, width.symm ▸ (mem_disc.mp hy).price⟩
    have k := ((safe.width.treat r).cap (a := a) (by
      obtain ⟨lo, hi⟩ := ha; constructor <;> linarith only [lo, hi])).mp hx
    exact fun t bt => k t (ab.trans bt)
  · let p : Patrol _ _ := ⟨q, K.real 8.5, by kshore⟩
    intro x i
    refine ⟨q.l.disk_low stores (by kshore [p.bulge_pos, q.breadth]) i, ?_⟩
    intro y hy h
    have w : y ∈ p.reef.water := by
      rcases stores.disk _ i y hy with sat|low
      · exact p.reef.outlying (by kshore [sat, p.reef.offset])
      · exact p.reef.inner (by kshore [low, p.bulge_pos, q.breadth])
    exact (h 8.5 (by norm_num)).not_gt w
  · intro a ha
    obtain ⟨lo, hi⟩ := ha
    let p : Patrol _ _ := ⟨q, K.real a,
      by kshore [K.real_strictMono.monotone lo, K.real_strictMono.monotone hi]⟩
    exact ⟨p.reef.v, time, rfl, rfl, Subset.refl _, Subset.refl _, fun _ => p.reef.launch p.rows⟩

end

/-!
## Numerical settings for basin geometry

Here we prepare for calls at actual events. The first issue is
one of units: the basin geometry works **in absolute coordinates
of the world**, even in a renewal where some prices may have
degenerated to zero.

* Obtain locales, widths, variation allowances for navigation.
* At dawn, stronger estimates, including for the diameters
  and aperture fees near short chords; we have to compare even
  dial fees to world fees.
-/

set_option genSizeOf false
set_option genInjectivity false

section
open scoped KSolve

open Ultra ZoomCalc Stage Canals AxK Room Room.Station T.Glide

variable [Request] [Design] [Block]

section

variable [Zoom]

/-- The absolute measures we'll use. -/
structure Pilot (m : T.Magnitude) (g : Hall K) (w u : ℝ) (θ : K) : Prop where
  v : m.Valid w
  day : g.d = m.pow 1
  time : g.h = m.h
  radial : g.s = m.s
  fee : θ = m.pow clearanceFee
  tiny : g.d ≤ 1e-9
  regular : g.ann.Regular u
  coarse : g.ann.Coarse (major m)
  quiet {x y} : Cart.size (x-y) ≤ g.d ^ s 760 → |g.off x - g.off y| ≤ 0.01

namespace Pilot

variable {m : T.Magnitude} {g : Hall K} {w u : ℝ} {θ : K} (p : Pilot m g w u θ)
include p

theorem locale [T.Ridge] [Loop] {G : Hy (Ground ℝ)} (h : T.Bridge.Sector m g.ann g.off G) :
    Locale g θ ∧ Stores g G :=
  Jetty.locale m p.v h p.day p.time p.radial p.fee (p.tiny.trans (by norm_num))

private theorem dial : KSolve.Dial g.d m.pow :=
  ⟨p.v.add, p.v.pos, p.v.anti.antitone, p.day.symm, p.tiny.trans (by norm_num)⟩

theorem lower {a} (h : Between (major m) a) : g.d ^ s 600 ≤ a :=
  le_trans (by unfold major; rw [le_div_iff₀ (p.v.pos _)]; ksolve (dial := p.dial) []) h.1

theorem breadth : 20 * bulge g ≤ wide g :=
  le_trans (by unfold bulge; ksolve (dial := p.dial) [])
    (mul_le_mul (p.lower p.coarse.a) (p.lower p.coarse.wide) (by ksolve (dial := p.dial) [])
      p.regular.a.1.le)

theorem lift (a b) (b0 : 0 ≤ b) (room : a ≤ b * g.d ^ s 600) :
    a / g.ann.len ≤ b :=
  (div_le_iff₀ p.regular.len.1).mpr
    (room.trans (mul_le_mul_of_nonneg_left (p.lower p.coarse.len) b0))

variable [GenericAPI.SizeTheory]

theorem lip {r x y} (h : Cart.size (y-x) ≤ r) :
    |g.level y - g.level x| ≤ 100 * r / g.ann.len := by
  rw [Hall.level, Hall.level, Ann.level, Ann.level, Ann.x, Ann.x, ← mul_sub,
    sub_sub_sub_cancel_right, abs_mul, abs_of_pos p.regular.a.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) p.regular.a_le).trans
    (p.regular.pitch_lip y x r (fun i => (Compass.comp (y-x) i).trans h))

theorem calm (l : Locale g θ) {x y} (h : Cart.size (y-x) ≤ 10 * step θ) :
    |g.level y - g.level x| ≤ 0.01 * bulge g ∧ |g.off y - g.off x| ≤ 0.01 := by
  have h' : Cart.size (y-x) ≤ g.d ^ s 760 :=
    h.trans (by ksolve (dial := p.dial) [l.step_le])
  refine ⟨(p.lip h').trans ?_, p.quiet h'⟩
  unfold bulge
  apply p.lift <;> ksolve (dial := p.dial) []

end Pilot

end

/-! ## Aperture and price at dawn -/

open Calendar D.Geo

abbrev anchor : ℝ := Lane.main.startWt / s 244.35

variable [Forecast] [Bell]

local notation "β" => Dawn.slip Lane.main

private theorem oldPage : (β).oldPage = firstMenu := by
  obtain ⟨u, hu⟩ := (Dawn.link .main).oldPage.exists_point
  rw [← hu, Dawn.opening]
  rfl

variable [Forecast.Ready]

private theorem H_rate : (β).dialPrices.W = Lane.main.startWt / s 244.55 := by
  rw [Slip.dialPrices, Dawn.age, oldPage, Dawn.x_eq]
  exact (mul_one_div _ (_ : ℝ)).trans (by rw [firstMenu_v (by decide +kernel)])

private theorem L_rate : (β).dialPrices.δ = Lane.main.startWt / s 244.5 := by
  rw [Slip.dialPrices, Dawn.age, oldPage, Dawn.x_eq]
  exact (mul_one_div _ (_ : ℝ)).trans (by rw [firstMenu_v (by decide +kernel)])

private theorem anchor_L : mon anchor ≤ (β).dial.Ldiam :=
  (Tag.lt (Tag.mon _) (Tag.of_exact (β).L_price (β).L_pos)
    (by rw [L_rate, anchor, Lane.startWt]; price [])).le

private theorem anchor_gap : mon anchor ≤ (β).dial.Δ :=
  (Tag.lt (Tag.mon _) (Tag.of_exact (β).dial_Δ (β).dial_Δ_pos)
    (by
      rw [Slip.prices_room, Dawn.x_eq, oldPage, firstMenu_v (by decide +kernel),
        anchor, Lane.startWt]
      price [])).le

private theorem all_small (k : Row) : k.diam (β).dial ≤ mon (s 740) := by
  refine (Tag.lt (Tag.of_exact ((β).diam_price k) ((β).diam_pos k)) (Tag.mon _) ?_).le
  cases k with
  | high => rw [Row.fee, H_rate, Lane.startWt]; price []
  | low | out => rw [Row.fee, L_rate, Lane.startWt]; price []
  | lip => rw [Row.fee, Slip.prices_a, Dawn.x_eq, Lane.startWt]; price []

private theorem diam_small : 100 * (β).dial.Ldiam ≤ (β).dial.Hdiam := by
  have o : (β).dial.Odiam < (β).dial.Hdiam :=
    Tag.lt (Tag.of_exact (β).O_price (β).O_pos) (Tag.of_exact (β).H_price (β).H_pos)
      (by rw [L_rate, H_rate, Lane.startWt]; price [])
  rw [D.Dial.Ldiam]
  karith [o, (β).O_pos]

section

variable {g : Hall K} {θ : K} {u : ℝ} (p : Pilot .base g 1 u θ)
include p

omit [Forecast] [Bell] [Forecast.Ready] in
private theorem pay : Stamp (clearanceFee / 2) θ.sqrt := by
  rw [p.fee]
  exact Tag.of_exact ((ExactPrice.mon _).sqrt (mon_pos _).le) (K.sqrt_pos.mpr (mon_pos _))

private theorem cube_fee [GenericAPI.SizeTheory] (x : KV 4) :
    cube x θ.sqrt ⊆ disc ((β).x / (β).page.v 244.25) x := by
  intro y d
  have h := (pay p).price.of_le (Cart.size_nonneg _) d
  refine mem_disc.mpr ((Cart.price_size.mp h).high ?_)
  rw [Dawn.x_eq, Dawn.page_eq, firstMenu_v (by decide +kernel), clearanceFee, Lane.startWt]
  price []

omit [Forecast] [Bell] [Forecast.Ready] in
private theorem win : 100 * θ.sqrt / g.ann.len < 0.001 * mon anchor := by
  rw [div_lt_iff₀ p.regular.len.1]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (p.lower p.coarse.len)
    (mul_nonneg (by norm_num) (mon_pos _).le))
  have C : Stamp 0 (100000 : K) :=
    .of_exact (by
      simpa only [map_ofNat] using ExactPrice.real (by norm_num : (100000:ℝ) ≠ 0)) (by norm_num)
  rw [p.day]
  have b := (C.mul (pay p)).lt ((Tag.mon anchor).mul ((Tag.mon 1).pow (s 600)))
    (by rw [clearanceFee, anchor, Lane.startWt]; price [])
  change _ < _ * (mon 1 ^ s 600)
  karith [b]

private theorem short (k : Row) :
    2 * k.diam (β).dial ≤ g.d ^ s 630 := by
  ksolve (dial := (show KSolve.Dial g.d mon from p.dial)) [all_small k, (β).diam_pos k]

/-- Numerical provisions for a morning. -/
private structure Focus (g : Hall K) (y : Slip) (θ : K) : Prop where
  short (k : Row) : 2 * k.diam y.dial ≤ g.d ^ s 630
  travel (x) : cube x θ.sqrt ⊆ disc (y.x / y.page.v 244.25) x
  diam_small : 100 * y.dial.Ldiam ≤ y.dial.Hdiam
  width : 100 * y.dial.Hdiam ≤ g.ann.a * g.ann.near
  chart_size : 1000 * y.dial.Hdiam ≤ g.ann.a * g.h
  ground : y.dial.Hdiam ≤ g.d ^ s 579.6
  clearance : 100 * K.sqrt θ < g.ann.len
  fee : 100 * K.sqrt θ / g.ann.len ≤ y.dial.Δ
  calm {x z} : Cart.size (z-x) ≤ K.sqrt θ →
    |g.level z - g.level x| ≤ 0.001 * y.dial.Ldiam ∧ |g.off z - g.off x| ≤ 0.01

private theorem focus [GenericAPI.SizeTheory] (l : Locale g θ) :
    Focus g β θ := by
  have pay := win p
  have h : 2 * (β).dial.Hdiam ≤ g.d ^ s 630 := short p .high
  have a := p.lower p.coarse.a
  refine ⟨short p, cube_fee p, diam_small, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ksolve (dial := l.half) [h, (β).H_pos, a, p.lower p.coarse.near]
  · rw [l.scales]
    ksolve (dial := l.half) [h, (β).H_pos, a]
  · ksolve (dial := l.half) [h, (β).H_pos]
  · rw [← div_lt_one p.regular.len.1]
    have t := (Tag.mon anchor).lt Tag.one (by rw [anchor, Lane.startWt]; price [])
    karith [t, pay]
  · karith [pay, mon_pos anchor, anchor_gap]
  · intro x z d
    have close := d.trans (l.clip.trans (by
      show step θ ≤ 10 * step θ
      karith [l.step_pos]))
    exact ⟨(p.lip d).trans (pay.le.trans
      (mul_le_mul_of_nonneg_left anchor_L (by norm_num))), (p.calm l close).2⟩

end

section

variable [Grain]

omit [Forecast] [Bell] [Forecast.Ready] in
private theorem p_stamp : Stamp 0 pipe.p :=
  .of_exact (.real Grain.pos.ne')
    (by simpa only [map_zero] using! K.real_strictMono Grain.pos)

omit [Bell] [Forecast.Ready] in
private theorem pipe_ok : pipe.Sound := by
  have fee : opening.first = Lane.main.startWt * c 72 := rfl
  have tiny : Grain.p ≤ 0.001 := Grain.tiny.trans (by norm_num)
  have small : Grain.ep ≤ 0.1 := calc
    _ ≤ Grain.p := mul_le_of_le_one_left Grain.pos.le
      (Real.sqrt_le_one.mpr (tiny.trans (by norm_num)))
    _ ≤ _ := tiny.trans (by norm_num)
  have narrow : pipe.p ≤ 0.001 := by
    kshore [show pipe.p ≤ K.real 0.001 from K.real_strictMono.monotone tiny]
  refine ⟨mon_pos _, p_stamp.pos, ?_, ?_, narrow, ?_, ?_, ?_⟩
  · simpa only [map_zero] using! K.real_strictMono Grain.ep_pos
  · exact ((Tag.mon _).lt p_stamp (by price [])).le.trans narrow
  · kshore [show pipe.ep ≤ K.real 0.1 from K.real_strictMono.monotone small]
  · exact ((ExactPrice.mon _).mul (.real Grain.ep_pos.ne')).low.mono (by
      rw [fee, Lane.startWt]; price [])
  · exact p_stamp.low.mono (by rw [fee, Lane.startWt]; price [])

end

open Silo Zinc

section

variable [Grain] [Peaks] [Facia] [Loom] [PiecerAll] [Widget] [Iron]
  [Backdrop] [Vista] [T.Ridge] [Loop] [GenericAPI.SizeTheory]

private theorem morning {c : Coupon} {u : ℝ}
    (slip : c.y.slip = β)
    (time : c.y.hall.h = K.of h)
    (sector : T.Bridge.Sector .base c.y.hall.ann c.y.hall.off dawnGround)
    (orient : c.y.hall.ann.orient = -1)
    (off : Mild c.y.hall.off)
    (p : Pilot .base c.y.hall 1 u (K.of Station.clearance))
    (shore : Shore c.y) (e : Pharos c.y) (safe : Wallet.FrameSafe c.y) (still : Wallet.Still c.y)
    (guards : Guards c)
    (sparks : ∀ v r, r.rank ≤ 8 → Sparks c v r) :
    Nonempty (Morning c) := by
  obtain ⟨l, m⟩ := p.locale sector
  have f : Focus c.y.hall c.y.slip (K.of Station.clearance) := slip.symm ▸ focus p l
  have level : Mild c.y.hall.level :=
    let pitch := p.regular
    { lifts := (LiftsOn.const _).mul (pitch.pitch_lifts.sub (.const _))
      time := fun x t => congrArg c.y.hall.ann.x (pitch.pitch_time t x)
      axial := fun z x => congrArg c.y.hall.ann.x (pitch.pitch_rot z x)
      turn := fun x => congrArg c.y.hall.ann.x (pitch.pitch_rev x) }
  have peak := safe.peak
  let lamp : Lantern c.y.hall c.y.slip.dial (K.of Station.clearance)
      (fun j => c.y.through j 0) :=
    { l := l
      w := u
      regular := p.regular
      diam_pos := c.y.slip.L_pos
      diam_small := f.diam_small
      width := f.width
      chart_size := f.chart_size
      ground := f.ground
      aperture := c.y.slip.dial_Δ_pos
      clearance := f.clearance
      fee := f.fee
      calm := f.calm
      through_low := e.through_low shore
      through_high := e.through_high shore
      mono := fun i => e.mono i 0
      p := pipe.p
      grain := ⟨p.day.trans_le ((Tag.mon 1).lt p_stamp zero_lt_one).le, pipe_ok.p_le⟩
      crest := Wallet.peak
      lip := peak.lip
      crest_range := peak.range
      mild_crest := ⟨peak.lifts, (fun x t => peak.time t x), peak.rot, peak.rev⟩
      mild_level := level
      mild_off := off
      mild_thru := e.mild safe still orient }
  exact ⟨⟨e, shore, safe, still, guards, sparks, lamp, rfl, rfl, m, f.short, f.travel, time,
    p.radial, pipe_ok⟩⟩

end

end

/-!
## Calls at actual events

We set out exactly what gauges we'll take from geometry and
year arithmetic, bundled in `Provisions`. We process events in
those terms, leaving it to collect the provisions later.

In particular, we interpret the magnitude powers in `Pilot` via
the world d, with its world powers, also when following
the calendar and letting the world index vary.
-/

section

open Ultra ZoomCalc Stage Silo Zinc T.Glide Canals AxK Room Room.Station D.Geo

variable [Request] [Design] [Forecast] [Block]
  [Peaks] [Grain] [Loom] [Facia]

section

variable [Zoom] [Desk] [Calendar]

@[expose] def measure : T.Magnitude :=
  ⟨fun t => K.of ((Calendar.visit d)^t)⟩

@[expose] def key : K := K.of (Calendar.visit Station.clearance)

structure Supplied (b : Brochure) : Prop where
  safe : Wallet.FrameSafe b
  off : Mild b.hall.off
  width : b.slip.width.wide ∈ Set.Ioc 0 b.hall.d
  pilot : ∃ u, Pilot measure b.hall Calendar.dw u key
  orient : b.hall.ann.orient = -1
  blade (x) : |b.hall.R x - cut x| ≤ 100*b.hall.d →
    roof b.hall x ∧ (u x ≤ 0.30 →
      b.hall.R x ∈ Set.Icc (0.116 - 0.33 * ep) (0.116 - 0.31 * ep))

end

variable [Aperture] [Vista] [Bell] [Rider]

abbrev Provisions : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {b : Brochure} {w : ℝ},
    p.OK → Event p 0 b w → Supplied b

variable [PiecerAll] [Iron] [HarmonyLoom] [Treasury]
  [RimPaid] [FlyPaid] [ArcPaid] [BridgePaid] [MatePaid] [WallPaid] [PolePaid]
  [GenericAPI.SizeTheory] [T.Ridge] [Loop] [Backdrop]

private theorem morning_event [Early] [T.Bridge.Dawn] [Widget] [Forecast.Ready]
    (all : Provisions) {b : Brochure} {w : ℝ} :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    Province.dawn.OK → Event Province.dawn 0 b w →
    Wallet.Still b → Shore b → Nonempty (Morning (Stagebill.mk 0 b w).coupon) := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  intro hp he still shore
  have age : (Calendar.slip 0).age = 0 := Dawn.age _
  have dw := Calendar.dw_early (Calendar.today.early (age ▸ by decide))
  have base : measure = .base := by
    unfold measure T.Magnitude.base
    congr
    funext t
    exact ((Reads.mon t).congr (.of_forall (stepR_eq t))).of_eq
  have hs : (Stagebill.mk 0 b w).OK _ := he
  have day := all hp he
  obtain ⟨u, p⟩ := day.pilot
  rw [base, dw] at p
  have e := pharos (main_lane hp hs) shore.foam
  refine morning he.edition.slip ?_ ?_ day.orient day.off p shore e day.safe still
    (Treasury.rich hp hs.solo).toGuards ?_
  · show b.hall.h = _
    rw [he.hall]; rfl
  · show T.Bridge.Sector _ b.hall.ann b.hall.off _
    rw [he.hall]; exact T.Bridge.Dawn.sector
  · intro v r h
    exact ((paid r hp hs).2 h).2 (he.edition.slip.symm ▸ age) dw v

variable [AxK.Theory] [StairTheory] [ArcTheory] [IntegrationTheory]

section

open Stage.Scenario
variable [AlmanacTables] [Script] [T.Bridge.Curtain] [Zoom] [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar

private theorem renewal_event (all : Provisions) {b : Brochure} {w : ℝ}
    (hp : Province.actual.OK) (he : Event Province.actual 0 b w) (still : Wallet.Still b) :
    BandBond (b.treat 0) := by
  let sb : Stagebill := ⟨0, b, w⟩
  have hs : sb.OK _ := he
  have day := all hp he
  obtain ⟨u, p⟩ := day.pilot
  have sector : T.Bridge.Sector measure b.hall.ann b.hall.off point.ground := by
    rw [he.hall]
    exact T.Bridge.Curtain.sector hp.main
  obtain ⟨l, m⟩ := p.locale sector
  have back : Wallet.back b 0 = cut := by
    rw [HarmonyLoom.loom_eq]
    funext x
    change b.hall.R x - ((shadowCard b.print).hall.R x - cut x) = _
    rw [he.card, ← he.hall]
    exact sub_sub_cancel _ _
  have q : Inspector sb.coupon key := by
    refine ⟨l, p.breadth, p.calm l, day.width, p.tiny, day.blade,
      back ▸ day.safe.back 0, ?_, Treasury.rich hp hs.solo, fun r => paid r hp hs⟩
    rw [HarmonyLoom.facia_eq]
    change Zinc.treat (shadowCard b.print).hall (shadowCard b.print).year.width.wide
      (atlasK b.print (b.ledger 0)) = _
    rw [atlasK, he.card, ← he.hall]
    rfl
  refine renew hp.main q day.safe still m ?_ ?_
  · show b.hall.h = _
    rw [he.hall]; rfl
  · show Wallet.awl b = _
    rw [Wallet.awl, he.edition.slip]; rfl

end

/-- The meridian basin paths. -/
theorem meridian [Early] [Press] [Head] [Harmony] [D.VisorTheory] [Forecast.Ready]
    (all : Provisions) :
    MeridianBasin where
  dawn hp he still shore h := by
    obtain ⟨a⟩ := morning_event all hp he still shore
    exact a.purvey h
  renew := renewal_event all

end

/-! ## Assembly -/

section
open Ultra ZoomCalc Stage Silo Zinc T.Glide

private theorem tiny_pow [Grain] : Grain.p ^ 30 ≤ 0.1 * Grain.ep := by
  have hi : Grain.p ≤ 0.1 := Grain.tiny.trans (by norm_num)
  have i : Grain.p ≤ 1 := hi.trans (by norm_num)
  have root : Grain.p ≤ Real.sqrt Grain.p := Real.le_sqrt_of_sq_le
    (by karith [i * Grain.pos])
  have pw := pow_le_pow_of_le_one Grain.pos.le i (show 3 ≤ 30 by decide)
  refine pw.trans ?_
  rw [pow_succ, pow_two, Grain.ep, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hi root Grain.pos.le (by norm_num)) Grain.pos.le

private theorem cut_low [Zoom] [Grain] [Peaks] (x : KV 4)
    (far : 2 ≤ Hall.radius x) (low : u x ≤ 0.30) :
    cut x = 0.116 - 0.32 * ep := by
  have ht : Zinc.lat x = Room.Zones.ray x 3 := by
    rw [Zinc.lat, max_eq_right far, div_eq_inv_mul]; rfl
  rw [u, ← ht] at low
  have p0 : 0 < p := by kshore [Grain.pos]
  have bound : (1 - Zinc.lat x ^ 2) / p^2 ≤ 0.39^2 := by
    apply (div_le_iff₀ (pow_pos p0 _)).mpr
    rw [← mul_pow]
    by_cases h : 0 ≤ 1 - Zinc.lat x ^ 2
    · rw [← K.sq_sqrt h]
      exact pow_le_pow_left₀ (K.sqrt_nonneg _) (((div_le_iff₀ p0).mp low).trans
        (by karith [p0])) _
    · exact (not_le.mp h).le.trans (sq_nonneg _)
  unfold cut
  dsimp only [Zinc.shape]
  rw [max_eq_left, sub_zero, mul_one, mul_zero, add_zero]
  exact le_trans (min_le_right ..) (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr bound) (by karith))

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]
  [Aperture] [Vista] [Bell] [Rider] [Margin]
  [T.Ridge] [Loop] [Cap] [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust]

variable [ExtraSmall] [AxK.Theory] [Peaks.OK]

private theorem edge [AlmanacTables] [Zoom] [Desk] [Calendar] {P : Province}
    (hp : P.OK) (x : KV 4) (hx : |P.hall.R x - cut x| ≤ 100 * P.hall.d) :
    roof P.hall x ∧ (u x ≤ 0.30 →
      P.hall.R x ∈ Set.Icc (0.116 - 0.33 * ep) (0.116 - 0.31 * ep)) := by
  have d := hp.depot.d_pos
  have hi : P.hall.d ≤ 1e-6 := hp.depot.d_small.trans (by karith)
  have tiny : P.hall.d ≤ p^30 / 1000 :=
    hp.margin.trans (by kshore [ExtraSmall.tiny])
  obtain ⟨l, r⟩ := abs_le.mp hx
  constructor
  · have m : P.hall.d ^ s 271.7 ≤ P.hall.d := by
      apply pow_le_of_le_one d.le (hi.trans (by karith))
      exact (Nat.cast_pos.mp (show (0:ℝ) < s 271.7 by price [])).ne'
    have peak : cut x ≤ Zinc.peak x - p^30 := Wallet.cut_le x
    exact ⟨by karith [l, d, tiny], by karith [r, d, tiny, m, peak]⟩
  · intro low
    have inner : 0 < P.hall.R x := by karith [l, hi, (Wallet.cut_range x).1]
    have spin := hp.conditions.coins.h.pos.trans_le hp.conditions.h_le_s
    have radius : 2 ≤ Hall.radius x := by
      have outside := (lt_div_iff₀ spin).mp inner
      karith [outside]
    rw [cut_low x radius low] at l r
    have close : 100 * P.hall.d ≤ 0.01 * ep := by kshore [tiny_pow, tiny]
    exact ⟨by karith [l, close], by karith [r, close]⟩

variable [Loom] [Facia] [Lock] [Forecast.Ready]

private theorem stock : Provisions := by
  intro _ _ _ _ p b w hp he
  obtain ⟨_, e⟩ := hp.depot.echo
  obtain ⟨_, o⟩ := hp.depot.exclusion
  refine ⟨Lock.frame (s := ⟨0, b, w⟩) hp he, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [he.hall]
  · exact ⟨⟨_, o.models⟩, fun x t => o.time t x, o.rot, o.rev⟩
  · rw [he.edition.slip, hp.depot.d_eq]
    let := hp.compact
    have f := Calendar.tailored hp.main Calendar.today
    have g := Calendar.patterns hp.main Calendar.today
    have pay : Calendar.dw < (Calendar.slip 0).fee.wide := by
      price [g.past_lb, f.past_wide, f.past_pos, Calendar.dw_nonneg]
    exact ⟨f.stamps.wide.pos, (f.stamps.wide.lt Calendar.stamp_scale pay).le⟩
  · exact ⟨_, hp.depot.mag, hp.depot.d_eq.trans season.one.symm, hp.depot.h_eq,
      hp.depot.s_eq, rfl, hp.depot.d_small.trans (by norm_num), e.regular, e.coarse,
      hp.depot.off_near⟩
  · exact e.position.orient.trans (ite_eq_left rfl)
  · exact edge hp

theorem assembly [PiecerAll] [Iron] [HarmonyLoom] [Treasury]
    [RimPaid] [FlyPaid] [ArcPaid] [BridgePaid] [MatePaid] [WallPaid] [PolePaid]
    [GenericAPI.SizeTheory] [Room.Station.Backdrop] [Canals.StairTheory]
    [ArcTheory] [IntegrationTheory] [Early]
    [Press] [Head] [Harmony] [D.VisorTheory] : MeridianBasin :=
  meridian stock

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Jetty.badges
  SmoothBranching.ADS.Ext.Relay.Jetty.assembly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

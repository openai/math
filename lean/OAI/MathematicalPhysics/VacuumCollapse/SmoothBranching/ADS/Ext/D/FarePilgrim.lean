module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Ensuring locality; the actual wallet

Verifying the station purse. First we give general
arguments in the geometry of the next year and the actual depth
doors of our purse. For instance:

* L short chords preserve the lower depth threshold as long
  as the latter isn't too high.
* A (glider) motions preserve observer depth.
* Hence, using the representation of the moves asserted
  in `Clip.Arcade`, the moves are well-defined on restrictions
  to the door. The same then goes for all recipe entries
  (as seen in `Treaty`). In particular we're set up to
  reuse exact rear values of surrogate outputs when the
  appropriate inputs aren't changed there.

Next, certifying the purse in the compact step (`makeWallet`).
We use not just these move laws but the completeness
and rear fencing, on wings at large width and including
after the axial motions. Completeness pays for recovery;
fencing lets us exploit the restriction on active locations;
all this holds the comparison together at two levels of
precision, exactly with a surrogate and up to required price
with full outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc T.Glide

public section

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Calendar refinement -/

section
omit [Request] [Design] [Forecast]

namespace Cadence

variable {m : K} {sp : Spacing K} (h : sp.Train IntK)

include h

theorem refine : Refine sp m .entered .refinement where
  back b := ⟨b.spin, Round.coarsen b.round h.fine_pos h.inherited_fine⟩
  project _ := rfl

theorem merge : Refine sp m .refinement .merged where
  back {a} b := by
    refine ⟨b.spin, ?_⟩
    change Round _ _ (a 2) _
    rw [b.round.1]
    exact Round.via_common h.merged_pos h.merged_div h.slow_div b.round.2
  project _ := rfl

theorem refines (c) : Refine sp m .entered c := by
  cases c
  · exact .refl
  · exact refine h
  · exact (refine h).trans (merge h)

end Cadence

/-! ## Axial geometry -/

namespace Sky
variable {a : Ann K} {p : ℝ} (h : a.Regular p) (v : Sky)

theorem turn_pos_shift (x) : v.turn.pos x = AxK.shiftT (v 0) (AxK.rot (v 1) x) := by
  rw [Sky.turn, Rotate.Iso.pos_az]
  funext i; fin_cases i <;> rfl

include h

theorem level_pos (x) : a.level (v.turn.pos x) = a.level x := by
  rw [v.turn_pos_shift, Ann.level, h.pitch_time, h.pitch_rot]
  rfl

theorem admit_pos {d : Dial K} {t : K} (x) :
    d.Admit a t (v.turn.pos x) ↔ d.Admit a t x := by
  rw [v.turn_pos_shift, Dial.admit_shift h]

end Sky
end

/-! ## Room at both ends -/

theorem Scope.Room.doorWide {s : Slip} {U : Set K4} (h : Room (width s) U) :
    doorWide s.year U :=
  h.mono (by change s.x * c 70 ≤ s.x * c 75; eprice [s.pos])

namespace Purse

variable (r : Purse)

theorem wax_start : 0.10e-6 * r.z.nextDial.W ≤ r.start :=
  Scope.Weather.wax_le_a.trans <| le_mul_of_one_le_left r.z.scale.a_pos.le (by norm_num)

theorem shaped (n : r.y.Normal) (t : r.y.time.Train IntK)
    (h : Scope.Weather r.h.ann r.z) : r.Shape where
  start_le_wall := by
    dsimp only [start, wall]
    ezprice +sign [r.z.scale.a, r.z.scale.Ldiam, r.z.scale.Ldiam_pos,
      h.ladder.δ_a, h.ladder.δ_pos]
  pos := by rw [n.X]; exact mon_pos _
  refine := Cadence.refine t
  merge := Cadence.merge t
  deck_wide := by
    refine (h.room_door h.width_fee ?_).doorWide
    ezprice [r.z.scale.Ldiam, h.width_fee]
  door_wide hv := (h.room_wax_door (hv.trans_left r.wax_start)).doorWide
  outer_wide hv := (h.room_wax_outer (hv.trans_left r.wax_start)).doorWide
  level_turn := Sky.level_pos h.ann
  ap_turn v := Sky.admit_pos h.ann v

end Purse

/-! ## Doors and chord moves -/

namespace Pilgrim

open Clip Geo.Echo

variable {s : Slip} {b : Ann K} (w : Scope.Weather b s)
  {φ : K} {q : K4}

private theorem range {x} : InRange s x ↔
    Fuzzy (K.real (-0.3) * s.dial.Ldiam) x ∧ Fuzzy x (2 * s.dial.Ldiam) := by
  rw [InRange, Fuzzy.range (ld_pos s).le (by norm_num) (by norm_num), map_ofNat]

private theorem inner {x} (lo : 0 ≤ φ) (hx : x ∈ s.dial.door b φ) :
    InRange s (b.level x) := by
  apply range.mpr
  refine ⟨hx.1.trans_left ((mul_nonpos_of_nonpos_of_nonneg ?_ (ld_pos s).le).trans lo), hx.2⟩
  rw [← map_zero K.real]
  exact K.real_strictMono.monotone (by norm_num)

include w

private theorem quiet {x} (lo : 0 ≤ x) (hx : InRange s x) :
    |x| ≤ b.a * b.quiet / 2 := by
  rw [abs_of_nonneg lo]
  have h := ld_pos s
  have l : s.dial.Ldiam ≤ s.dial.Hdiam := w.diam_le .low
  refine ((range.mp hx).2.two_mul (by positivity)).trans (le_trans ?_ w.band_depth)
  linarith only [h, l]

theorem seat (lo : 0 ≤ φ) {x} (hx : x ∈ s.dial.door b φ) :
    ∃ q, InRange s (q 2) ∧ Fuzzy φ (q 2) ∧ b.pocketChart q = x := by
  have i := inner lo hx
  obtain ⟨q, hq, rfl⟩ := Door.exists_pocket w.ann
    (Door.tube w.ann (quiet w (hx.1.nonneg lo) i))
  refine ⟨q, ?_⟩
  rw [← Door.level_chart w.ann hq]
  exact ⟨i, hx.1, rfl⟩

theorem mem (lo : 0 ≤ φ) (hq : InRange s (q 2)) (hq' : Fuzzy φ (q 2)) :
    b.pocketChart q ∈ s.dial.door b φ := by
  have i := Door.band w.ann (quiet w (hq'.nonneg lo) hq)
  simp only [Dial.door, Set.mem_ofPred_eq, Door.level_chart w.ann i]
  exact ⟨hq', (range.mp hq).2⟩

variable {B : Type} {active : Bool} {r : Track B}

/-- On any such door, moves of the chamber respect restriction. -/
theorem locality (a : Arcade b s active r)
    (lo : 0 ≤ φ) (hi : Fuzzy φ (2e-7 * s.dial.Ldiam))
    (room : WideZ (s.dial.door b φ)) :
    r.Locality (s.dial.door b φ) where
  wide := room
  echo {E} hE z _ _ hf hg eq := by
    intro x hx
    obtain ⟨q, hq, j, rfl⟩ := seat w lo hx
    rcases a.move hE with ⟨_, _, short⟩ | ⟨_, _, long⟩
    · obtain ⟨_, sh⟩ := short _ (q 3) hq
      have seat := short_center s q
      apply sh.congr z z seat hf hg
      intro h hh
      obtain ⟨i, k⟩ := sh.legal seat hh
      apply eq (mem w lo i ?_)
      exact (le_total _ _).elim (fun small => j.trans_right (k small)) hi.trans_right
    · obtain ⟨_, gl⟩ := long _ (q 3) hq
      have seat := alcove_center b s q
      apply gl.congr z z seat hf hg
      intro h hh
      have e := gl.x seat (Ping.near seat hh)
      exact eq (mem w lo (e.symm ▸ hq) (e.symm ▸ j))

end Pilgrim

theorem Purse.Shape.locality {r : Purse} (h : r.Shape)
    (w : Scope.Weather r.h.ann r.z) (a : Clip.Arcade r.h.ann r.z true r.active.air)
    (φ) (n : r.At φ) : r.active.air.Locality (r.door φ) := by
  refine Pilgrim.locality w a (n.1.nonneg ?_) (n.2.trans_right ?_) ⟨_, h.door_wide n.1⟩
  · exact mul_nonneg (by norm_num) r.z.scale.a_pos.le
  · exact mul_le_mul_of_nonneg_right (by norm_num) r.z.scale.Ldiam_pos.le

theorem Scope.Weather.center_aperture {b s} (h : Scope.Weather b s) (i) :
    s.dial.Ap b 1000 (b.a * b.center i) := by
  refine Or.inr ⟨i, 0, by simp [Turn], ?_⟩
  intro r hr
  rw [add_zero, sub_self, abs_zero]
  have l : 0 ≤ K.real r := by
    rw [← map_zero K.real]
    exact K.real_strictMono.monotone hr.le
  refine add_nonneg (sub_nonneg.mpr ?_) (mul_nonneg l s.scale.Δ_pos.le)
  ezprice +sign [h.ann.a.pos, h.ann.a.inv, h.ann.door.pos, h.ann.door.inv,
    h.ladder.χ_pos, h.ladder.χ_Δ, s.scale.Δ]

/-! ## Coverage at a slot

Our probes use lobbies seen after axial motions. Buoy geometry
transports neatly, keeping the *same* slot. -/

omit [Request] [Design] [Forecast] in
theorem Sky.turn_pocket {b : Ann K} {p} (h : b.Regular p)
    (v : Sky) {q} (hq : q ∈ b.pocketBand) :
    ∃ q', v.turn.pos (b.pocketChart q) = b.pocketChart q' ∧
      q' 2 = q 2 ∧ q' 3 = q 3 := by
  have hb : b.pocket q ∈ b.band := hq
  refine ⟨b.unpocket (slide (v 0) (v 1) (b.pocket q)), ?_, ?_, ?_⟩
  · rw [v.turn_pos_shift]
    simp only [Ann.pocketChart, Function.comp_apply, h.pocket_unpocket, h.chart_slide hb]
  · change b.x (b.pocket q 2 + 0) = q 2
    rw [add_zero]
    exact congrFun (h.unpocket_pocket q) 2
  · change (b.pocket q 3 + 0) * b.a = q 3
    rw [add_zero]
    exact congrFun (h.unpocket_pocket q) 3

namespace Pilgrim

open Geo Rotate

/-- Conditions needed at a given point of a given wing, under a
given axial motion, to prove local coverage and confinement.
Outputs in the rotated frame. -/
structure Safe (b : Ann K) (s : Slip) (w : Wing K) (x : K4) : Prop where
  hard : Studio.Rescue.Hard w x
  samples (O U) : x ∈ Samples (3 * s.dialPrices.δ) O U w →
    ∃ z ∈ U, b.level z ≤ 0.003 * s.dial.Ldiam ∧ s.dial.Admit b 245 z

omit [Request] [Design] [Forecast] in
private theorem rotate {p} {c : Coil} {a : Sky} {x : K4} {r}
    (reg : c.b.Regular p)
    (plain : c.wing.Plain)
    (h : c.Highlight (a.turn.pos x))
    (ctl : (Breeze.wing a.turn c.wing).Aperture r) :
    Studio.Rescue.Hard (Breeze.wing a.turn c.wing) x ∧
    ∀ O U, x ∈ Samples (3 * c.fee) O U (Breeze.wing a.turn c.wing) →
      ∃ z ∈ U, c.b.level z ≤ 0.002 * c.diam ∧ c.d.Admit c.b 246 z := by
  constructor
  · obtain ⟨u, lu, pu⟩ := h.lamp
    obtain ⟨_, cn, sh, hn, _⟩ := h.full lu pu
    refine ⟨u, ?_, ?_, ?_, Or.inr hn⟩
    · rw [Breeze.wing_pos, pu, Iso.pos_symm_pos]
    · exact sh.ge.trans' (by norm_num)
    · exact cn.ge.trans' (by norm_num)
  rintro O U ⟨v, z, _, flash, pv, u, near, lu, pu⟩
  -- v is root, u is where x is sampled
  let y := (Breeze.wing a.turn c.wing).hit z v
  have lv : 0 < c.wing.chart.light v := by
    have j := ctl.light (lt_of_lt_of_le (by norm_num) flash.canvas)
    exact lt_of_lt_of_le zero_lt_one j.ge
  have e : a.turn.pos y = c.wing.chart.pos v := by
    rw [show y = a.turn.symm.pos (c.wing.hit z v) from rfl, Iso.pos_pos_symm,
      Wing.hit, Wing.enter, plain.skew]
    exact congrArg _ (add_zero _)
  refine ⟨y, pv, ?_⟩
  rw [← Sky.level_pos reg a y, ← Sky.admit_pos reg a y, e]
  refine h.nearby ?_ ?_ lv near.sub_symm
  · obtain ⟨_, pos, low⟩ := lu
    exact lt_of_lt_of_le (by rw [← map_zero K.real]; exact K.real_strictMono pos) low
  · rw [pu, Breeze.wing_pos, Iso.pos_pos_symm]

variable [Widget]
    {v : Vintage} {p : Wiring v} {f : Year.Cell → Bool → K → K}
    {m : Year.Cell} {e : Bool} {y : K}

theorem safe (b : Buoys p f) (hy : f m e y ≠ 0)
    {q} (hq : q ∈ v.ann.pocketBand)
    (near : |q 3 - y| ≤ 0.0011 * Row.low.ℓ v.dial)
    (level : |v.ann.level (v.ann.pocketChart q)| ≤ 2e-7 * v.dial.Ldiam)
    (u a : Sky) {r} {w}
    (eq : w = Breeze.wing a.turn ((v.stave false m).wing e))
    (ctl : w.Aperture r) :
    Safe v.ann v.slip w (u.turn.pos (v.ann.pocketChart q)) := by
  obtain ⟨mem, low, _⟩ := b.support hy
  rw [p.stave false mem] at eq
  subst w
  let c := p.coil false m e
  let x := u.turn.pos (v.ann.pocketChart q)
  have hi : c.Highlight (a.turn.pos x) := by
    rw [Door.level_chart p.fresh.regular hq] at level
    obtain ⟨q', pos, e₂, e₃⟩ := Sky.turn_pocket p.fresh.regular (u + a) hq
    dsimp only [x]
    rw [← Iso.pos_trans, ← Sky.turn_add, pos]
    exact b.highlight hy _ (by
      rw [e₂]
      exact level.trans (mul_le_mul_of_nonneg_right (by norm_num) v.slip.scale.Ldiam_pos.le))
      (by rwa [e₃])
  obtain ⟨hard, samples⟩ := rotate p.fresh.regular (p.tuned _ mem _).plain hi ctl
  have fee : c.fee = v.slip.dialPrices.δ := by
    change (row m).fee v.slip = _
    rw [low]
    rfl
  have diam : c.diam = v.dial.Ldiam := by
    change ((row m).ℓ v.dial)^2 = _
    rw [low]
    exact K.sq_sqrt v.slip.scale.Ldiam_pos.le
  rw [fee, diam] at samples
  refine ⟨hard, fun O U s => ?_⟩
  obtain ⟨z, hz, lz, ap⟩ := samples O U s
  exact ⟨z, hz, lz.trans (mul_le_mul_of_nonneg_right (by norm_num) v.slip.scale.Ldiam_pos.le),
    ap.mono v.slip.scale.Δ_pos.le (by norm_num)⟩

end Pilgrim

/-! ## Whole and confined -/

namespace Pilgrim
open Geo Rotate Scope

section
omit [Request] [Design] [Forecast]

variable {U : Set K4} {w : Wing K}

private theorem fenced_breeze (h : Fenced w U) (i : Iso)
    (inv : ∀ x, i.pos x ∈ U ↔ x ∈ U) : Fenced (Breeze.wing i w) U := by
  rintro x y ⟨l, s, t, lt, ls, px, py, geom⟩ hx
  apply (inv y).mp
  refine h ⟨l, s, t, lt, ls, ?_, ?_, geom⟩ ((inv x).mpr hx)
  · rw [← px, Breeze.wing_pos, Iso.pos_pos_symm]
  · rw [← py, Breeze.wing_pos, Iso.pos_pos_symm]

private theorem whole_breeze (h : Whole w U) (i : Iso)
    (inv : ∀ x, i.pos x ∈ U ↔ x ∈ U) : Whole (Breeze.wing i w) U := by
  intro a ha
  have m := (inv _).mpr ha
  rw [Breeze.wing_pos, Iso.pos_pos_symm] at m
  exact h m

end

variable (b : Ann K) (s : Slip)

abbrev entry := 3 * s.dial.a
abbrev porch := s.dial.door b (entry s)
abbrev shore := outer b s.dial (entry s)

/-- Per-wing geometry needed: completeness for the two
bulletin charges, and confinement at the exterior. -/
structure Ashore (needed : Prop) (w : Wing K) : Prop where
  inner : needed → Whole w (porch b s)
  exterior : Whole w (shore b s)
  fenced : Fenced w (shore b s)

namespace Ashore
variable {b s} {w : Wing K} {n : Prop}

theorem turn (h : Ashore b s n w)
    {p} (reg : b.Regular p) (a : Sky) : Ashore b s n (Breeze.wing a.turn w) := by
  have inv (x) : a.turn.pos x ∈ porch b s ↔ x ∈ porch b s := by
    simp only [porch, Dial.door, Set.mem_ofPred, Sky.level_pos reg]
  have out (x) : a.turn.pos x ∈ shore b s ↔ x ∈ shore b s :=
    and_congr (inv x) (not_congr (Sky.admit_pos reg a x))
  exact ⟨fun hn => whole_breeze (h.inner hn) _ inv, whole_breeze h.exterior _ out,
    fenced_breeze h.fenced _ out⟩

theorem low (wx : Scope.Weather b s) {f crop}
    (t : Tide b s.dial f .low crop w) : Ashore b s n w := by
  have hb : 0 ≤ entry s := mul_nonneg (by norm_num) s.scale.a_pos.le
  exact ⟨fun _ => (t.whole_tier_zero rfl hb).sub (fun _ hx => hx.1),
    t.whole_outer hb, t.fenced_outer wx (by simp)⟩

end Ashore

/-! ## The cost of programs -/

open Studio

/-- For the treaty gap it's enough to compare zero programs. -/
theorem charge [Logic.Theory] [RawTheory]
    {y : Year} {s : Studio} (m : s.Mint y 0 ∅)
    {a g f} {t : ℝ} {F : MF}
    (lt : 13 ≤ t) (ut : t ≤ 30) (h : (s.single a g f).Fine)
    (hg : Price (hot y) (g - s.venue a))
    (hf : ∀ i, Price (t * y.p 0) (f i))
    (cmp : (s.single a g 0).Fine → (s.single a g 0).Warm y →
      Price (110 * y.p 0) (F - (s.single a g 0).F)) :
    Price ((t + 23.95) * y.p 0) (F - (s.single a g f).F1) := by
  have z : (s.single a g 0).Fine :=
    { head := h.head
      g_uniform := h.g_uniform
      g_bounded := h.g_bounded
      f_uniform := fun _ => .zero
      f_bounded := fun _ => ⟨0, Price.zero⟩ }
  have hot : hot y ≤ y.p 0 := by
    linarith only [hot_pos y, hot_cheap y 0, cheap_p y 0]
  have pos : 0 ≤ y.p 0 := (hot_pos y).le.trans hot
  have ok := hg.mono (cool_hot y)
  have wz : (s.single a g 0).Warm y := warm_single ok (fun _ => Price.zero)
  have wf : (s.single a g f).Warm y :=
    warm_single ok fun i =>
      (hf i).mono ((cool_hot y).trans (hot.trans
        (le_mul_of_one_le_left pos (by linarith only [lt]))))
  have close := cmp z wz
  rw [← m.single_F1_zero z] at close
  refine Price.sub_trans (close.mono (mul_le_mul_of_nonneg_right (by linarith only [ut]) pos))
    (m.price_program m.fancy z wz h wf ?_).2
  intro i
  rw [ask, ite_eq_right (Set.notMem_empty _), Pi.zero_apply, zero_sub]
  exact (hf i).neg.mono (by linarith only [pos])

end Pilgrim
end

/-! ## The actual certification, on step to next year's studio -/

open Silo Stage Clip Geo Scope

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [Relay.Loom] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]
variable [Forecast.Ready] [Early] [T.Glide.Safe] [FrontTheory]
variable [Studio.HaloTheory] [Ward] [Beacons] [Valid] [Ahead]
variable [RawTheory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
  [HullTheory] [Lucid.LucidTheory] [ArcTheory] [Plate.Theory] [Logic.Theory] [Stave.Theory]

local notation "HL" => ahead.hall
local notation "ANN" => ahead.hall.ann
local notation "YS" => (Calendar.slip 0)
local notation "ZS" => ahead.slip
local notation "YR" => ahead.slip.year
local notation "WX" => Ahead.view.weather
local notation "VNT" => ahead.toTicket.vintage

namespace Pilgrim

-- Shared application context for helpers within the final proof

set_option linter.unusedSectionVars false

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem shape : purse.Shape :=
  purse.shaped (Calendar.normal _) (Calendar.train Calendar.today) WX

theorem fresh : (VNT).Fresh :=
  Passport.fresh_next

/-! ### Sync and healthy venues -/

theorem beatSync {a c} (h : Beat c (YS).time (HL).mz a) (b) :
    sync (a+b) b .ident :=
  Sync.period ((Cadence.refines (Calendar.train Calendar.today) c).back h).round h.spin b

theorem view (active) {a b i} (h : sync a b i) :
    (cabinet active).look.Sync YR a b i :=
  (Valid.ready active).sync_look ⟨Valid.nom active h, Valid.cell active h⟩

theorem halo (active) : (cabinet active).look.Halo YR 0 ∅ := by
  have h := (Valid.ready active).halo
  rw [cabinet_drive] at h
  exact h

theorem shines : purse.Shines (cabinet true).look where
  halo := halo true
  graph _ _ := rfl
  healthy v x := by
    have e : Shimmer.bed (purse.active.venue v) x = ((cabinet true).lobby v).base x :=
      Matrix.ext fun _ _ => KC.ofK_re _
    exact e.symm ▸ Valid.healthy true v x

/-! ### Coverage -/

theorem wing (active) (v a e) :
    (((cabinet active).lobby v).stave a).wing e =
      Breeze.wing v.turn ((ahead.stave .full a (v 2)).wing e) :=
  rfl

variable {a : Year.Cell}

theorem row_low : row a = .low ↔ a.rank = 0 ∧ ¬ isLip a := by
  simp [row, ite_eq_iff, isLip]
  exact Or.inl

theorem vintageCell : a ∈ (cabinet false).cells ↔ a ∈ (VNT).cells ∧ row a = .low := by
  rw [mem_cabinet]
  simp only [Bool.false_eq_true, false_and, or_false, row_low]
  refine and_congr_left fun h => ?_
  rw [mem_cells_inner (sector_inner.mpr (by rw [h.1]; decide))]
  exact and_iff_left fun f => Bool.false_ne_true f |>.elim

theorem vintageWing (ha : a ∈ (VNT).cells) (v e) :
    (((cabinet true).lobby v).stave a).wing e =
      Breeze.wing v.turn (((VNT).stave false a).wing e) := by
  rw [wing, Brochure.stave, Ticket.stave, sector_inner.mpr (cells_rank ha)]
  rfl

theorem shelter : ∃ f, Shelter f := by
  obtain ⟨p⟩ := fresh.wiring
  obtain ⟨f, b⟩ := Beacons.buoys p
  refine ⟨f, b.uniform, b.turn, b.range, ?_, ?_, ?_⟩
  · intro y hy
    refine (Finset.sum_subset (s₂ := (VNT).cells)
      (fun a ha => (vintageCell.mp ha).1) ?_).trans (b.sum hy)
    intro a ha h
    refine Finset.sum_eq_zero fun e _ => ?_
    by_contra ne
    exact h (vintageCell.mpr ⟨ha, (b.support ne).2.1⟩)
  · intro a e y ne
    obtain ⟨mem, low, ap⟩ := b.support ne
    exact ⟨vintageCell.mpr ⟨mem, low⟩, ap⟩
  intro a e y hy q hq near ap level u
  obtain ⟨mem, low, -⟩ := b.support hy
  have ok (v) : Safe ANN ZS ((((cabinet true).lobby v).stave a).wing e)
      (u.turn.pos ((ANN).pocketChart q)) := by
    obtain ⟨_, rich, -⟩ := ((Valid.ready true).snap_ready v
      (cells_mono (vintageCell.mpr ⟨mem, low⟩))).footing
    exact safe b hy hq near level u v (vintageWing mem v e) (rich.pen e).aperture
  refine ⟨(Sky.admit_pos (WX).ann u _).mpr ap, ?_, fun v => (ok v).hard,
    fun v => (ok v).samples _⟩
  simpa only [Hall.level, Sky.level_pos (WX).ann] using level

theorem widthPen (a i) : (YR).x * c 75 ≤ (YR).pen a i := by
  refine le_trans ?_ ((YR).width_bounds _ _).1
  eprice [(YR).pos]

theorem attic_pen {a e x} (h : Stageable a e x) (v : Sky) (U : Set K4) :
    let s := ((cabinet true).lobby v).stave a
    x ∈ Rotate.Samples ((YR).pen a 20000) (Rotate.offsets s) U (s.wing e) →
    ∃ y ∈ U, (HL).level y ≤ 0.003 * (ZS).dial.Ldiam ∧ (ZS).dial.Admit ANN 245 y := by
  rintro s ⟨b, z, hz, flash, hit, c', near, light, eq⟩
  refine h.attic v U ⟨b, z, hz, flash, hit, c', near.mono (le_trans ?_ (widthPen ..)), light, eq⟩
  change _ ≤ (ZS).x * c 75
  have k : 4 * (ZS).dialPrices.δ ≤ (ZS).x * c 70 := (WX).width_fee
  eprice [k, (ZS).pos]

/-! ### Whole wings and erasure -/

variable {active : Bool}

theorem ashore (ha : a ∈ (cabinet active).cells) (v e) :
    Ashore ANN ZS (a.rank ≠ 4) ((((cabinet active).lobby v).stave a).wing e) := by
  obtain ⟨cell, rank⟩ := mem_cabinet.mp ha
  have p := Ahead.view.profile a cell (v 2) e
  rw [wing]
  refine Ashore.turn ?_ (WX).ann _
  rcases rank with low | ⟨_, long⟩
  · obtain ⟨_, t⟩ := p.short (by rw [low.1]; decide)
    rw [row_low.mpr low] at t
    exact Ashore.low WX t
  · have t := p.long long
    exact ⟨fun h => (h long).elim, t.whole_outer WX, t.fenced_outer WX⟩

theorem room (a) {U : Set K4} (wide : doorWide YR U) :
    Room (((YR).key a).w 0) U :=
  Room.mono wide (widthPen a 0)

theorem live {v f} (h : purse.Sheltered v f) :
    (cabinet true).Live v f (purse.outer purse.start) where
  near x hx := ⟨_, shape.outer_wide (.refl _) x hx⟩
  trail a ha e := by
    obtain ⟨_, rich, lt⟩ := ((Valid.ready true).snap_ready v ha).footing
    intro _ _ _ _
    exact (ashore ha v e).fenced.trail
      (room a (shape.outer_wide (.refl _))) (rich.pen e) lt
  solo i hi := (Bool.false_ne_true (i.yes.2.2.2.1.symm.trans hi)).elim
  txn i _ x hx := by
    by_contra ne
    obtain ⟨_, hy, _, ap⟩ := attic_pen (stageable (h i x ne)) v (purse.outer purse.start) hx
    exact hy.2 (ap.mono (ZS).scale.Δ_pos.le (by norm_num))

theorem erasure : purse.Erasure (cabinet true).look := by
  intro _ _ _ fine shelter
  obtain ⟨vac, optics⟩ := (Valid.ready true).erase fine (live shelter)
  exact ⟨vac, fun _ rim outer => optics ⟨rim, outer⟩⟩

/-! ### Recovery windows and comparisons -/

open Studio

theorem qA : 110 * (YR).p 0 ≤ gain YR 4 := by
  have e : (YR).p 4 = (YR).p 0 * (10^32)^4 := by
    simp [Year.p]
  rw [gain, Year.cheap, e]
  have hp : 0 < (YR).p 0 := purse.p_pos
  linarith only [hp]

theorem pCap_aux (y : Year) (j : Year.Rank) :
    110 * y.p j ≤ 0.99 * y.cap := by eprice [y.pos, j.isLt]

theorem PCap_aux (y : Year) (j : Year.Rank) :
    100 * y.P j ≤ 0.99 * y.cap := by eprice [y.pos, j.isLt]

theorem cap (y : Year) : 0.99 * y.cap ≤ y.cap := by eprice [y.pos]

theorem window (active) (v f U) (sub : U ⊆ purse.door purse.start)
    (wide : doorWide YR U) :
    (cabinet active).studio.Window YR 0 v f U (110 * (YR).p 0) := by
  have h := Valid.ready active
  refine h.window_clean wide (pCap_aux YR _) (cabinet_drive active) ?_
  intro a ha
  by_cases four : a.rank = 4
  · right
    rw [four]
    exact qA
  left
  exact fun _ => (h.snap_ready v ha).clean_of_whole (room a wide)
    (fun e => ((ashore ha v e).inner four).sub sub)

theorem outerWindow (v f U) (sub : U ⊆ purse.outer purse.start)
    (wide : doorWide YR U) :
    (cabinet true).studio.Window YR 0 v f U (100 * (YR).P 31) := by
  have h := Valid.ready true
  refine h.window_clean wide (PCap_aux YR _) (cabinet_drive true) ?_
  intro a ha
  left
  exact fun _ => (h.snap_ready v ha).clean_of_whole (room a wide)
    (fun e => (ashore ha v e).exterior.sub sub)

theorem excl (a) (ha : a ∈ (cabinet true).cells)
    (hn : a ∉ (cabinet false).cells) :
    110 * (YR).p 0 ≤ gain YR a.rank := by
  obtain ⟨cell, low | long⟩ := mem_cabinet.mp ha
  · exact (hn (mem_cabinet.mpr ⟨cell, Or.inl low⟩)).elim
  · rw [long.2]
    exact qA

local notation "s+" => Cabinet.studio (cabinet true)
local notation "s-" => Cabinet.studio (cabinet false)

theorem treaty : Treaty YR s+ s- (purse.door purse.start) (purse.outer purse.start) where
  active := (halo true).toMint
  blank := (halo false).toMint
  silent := preview_empty
  venue := rfl
  lambda := rfl
  blank_window := window false
  window := window true
  outer_window := outerWindow
  gap v g _ _ vm lt ut h hg hf symm fine symm' warm sky same := by
    have m := (halo true).toMint
    refine charge m lt ut h hg hf ?_
    intro fine0 warm0
    have ok : ((s+).single v g 0).Audible YR :=
      ⟨fine0, warm0, m.symm_single symm⟩
    exact ((Valid.ready false).compare_zero (Valid.ready true)
      (show vm.Audible YR from ⟨fine, warm, symm'⟩) ok
      ((pCap_aux YR 0).trans (cap YR))
      (same.trans ((s+).single_g0 _ _ _ m.cap_pos).symm) rfl rfl rfl
      (congrArg (cabinet false).lobby sky)
      (fun _ ha hn => (hn (cells_mono ha)).elim) excl
      (funext fun i => (preview_empty.false i).elim) rfl).1
  reheat v g vm h hg symm fine symm' warm sky same fzero := by
    have m := (halo true).toMint
    have ok : ((s+).single v g 0).Audible YR :=
      ⟨h, warm_single (hg.mono (cool_hot _)) (fun _ => Price.zero), m.symm_single symm⟩
    exact ((Valid.ready true).reheat
      (show vm.Audible YR from ⟨fine, warm, symm'⟩) ok
      (same.trans ((s+).single_g0 _ _ _ m.cap_pos).symm) sky fzero).1.mono
        ((PCap_aux YR 31).trans (cap YR))

theorem delta : (ZS).dialPrices.δ = (ZS).x * db (YS).page := by
  dsimp only [Slip.dialPrices, Dial.fees]
  have ha : (ZS).age.val = min ((YS).age.val + 1) 31 := Calendar.today.age_next
  have ne : (ZS).age ≠ 0 := by omega
  rw [ite_eq_right (by simp [ne])]
  rfl

end Pilgrim

open Pilgrim

public theorem makeWallet : WalletTheory where
  valid := Purse.validate shape treaty shines (Valid.rotates true)
    (shape.locality WX (Valid.arcade true)) erasure
  shines := shines
  erasure := erasure
  deckWide := shape.deck_wide
  shelter := shelter
  attic_pen := attic_pen
  center := (WX).center_aperture
  seq := fresh.seq
  delta := delta
  χ := mul_one_div _ _
  Δ := mul_one_div _ _
  regular := (WX).ann
  period active _ _ h b := Valid.sync active (beatSync h b)
  periodView active _ _ h b := view active (beatSync h b)
  rotatesView active _ _ := view active (Sync.rotates ..)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.makeWallet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

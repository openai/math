module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Setup for one wing

Background for constructing the assignments of `Pass.Theory` and proof
that there's a workspace. This includes the launch-only safety cutoff
(compare ADS breact). See:

* `Station.works`;
* `glow` (launch-only part of the workspace mask), with estimates
  and invariance;
* `through_Y` and `lift_Y` (access to the regions used for the split);
* `beta` (narrow pulse).

Here `Y` is the posed chart at *fixed offset* (the middle of the band),
including the spectator; we'll use this a lot later on.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal to the preparation construction; keep contract parameters uniform in blocks.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Credit DSL
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Data common to both preparations on one wing. -/
structure Station where
  e : Venue
  r : Tray
  set : Cover.Problem e.Wings
  χ : Z → K
  w : e.Wings
  i : Fin e.y.steps
  d : ℝ
  ok : e.OK
  manifest : Manifest r e
  route : Route r e set χ

namespace Station
variable (s : Station)

abbrev g := s.e.gear s.w.1
abbrev f := s.e.wing s.w
abbrev nom := s.e.nom

/-! ## Scales, in order from narrow offset fees to large exponents -/

abbrev u := s.e.y.uThin
abbrev step := s.e.y.step
abbrev B := s.e.y.B0
abbrev fee := Tone.fee s.e.y s.e.j
abbrev R := radial s.e.y s.e.j s.i.val
abbrev room := Tone.room s.e.y s.e.j
abbrev P := s.g.pitch

theorem tiny :
    0 < s.g.offset ∧ s.g.η = s.g.offset ∧
    1e12 * s.g.offset < s.u ∧ 1e12 * s.u < s.step ∧ s.step ≤ s.g.b := by
  change 0 < s.e.y.η ∧ s.e.y.η = s.e.y.η ∧ 1e12 * s.e.y.η < s.u ∧
    1e12 * s.u < s.step ∧ s.step ≤ s.e.y.charge
  yearprice []

theorem page_gt : Year.aimPage s.e.j < Year.penPage s.w.1 :=
  (congrArg Year.aimPage (Parcel.mem_active.mp s.w.1.property).2).symm.trans_lt
    (Year.aim_lt_pen _)

theorem index : (s.i.val : ℝ) < s.e.y.steps := Nat.cast_lt.mpr s.i.isLt

theorem scales :
    0 < s.g.b ∧ 1e12 * s.g.b < s.B ∧ 1e15 * s.B < s.fee ∧
    1e12 * s.fee < s.R ∧ 1e12 * s.R < s.room ∧
    1e12 * s.room < s.P ∧ s.P < s.e.y.x * c 150 := by
  rw [show s.g.b = s.e.y.charge from rfl, show s.P = s.e.y.pen s.w.1 20000 from rfl]
  unfold R radial
  refine ⟨by yearprice [], by yearprice [], ?_, by yearprice [], ?_, ?_, by yearprice []⟩
  · calc
      _ ≤ 1e15 * s.e.y.aim s.e.j 0 :=
        mul_le_mul_of_nonneg_left (Year.width_bounds ..).1 (by norm_num)
      _ < _ := by yearprice []
  · yearprice [s.index]
  · yearprice [s.e.y.page_gap s.page_gt 300000 20000]

theorem wide :
    0 < s.g.b ∧ 1e12 * s.g.b < s.B ∧ 1e12 * s.B < s.R ∧ 1e12 * s.R < s.P := by
  obtain ⟨a, b, c, d, e, f, -⟩ := s.scales
  exact ⟨a, b, by karith [a, b, c, d], by karith [a, b, c, d, e, f]⟩

end Station

/-! ## The latch law -/

variable [Stave.Theory]

theorem latchVenue {e : Venue} (h : e.OK) (w : e.Wings)
    {v v' t z} (j : e.group.Jump v v' t z) :
    LatchLaw (e.gear w.1) (e.wing w v) (e.wing w v') (Iso.az t z) := by
  have c := h.active w
  have m := (c.turns j).stave.wing w.2
  rw [Bool.xor_false] at m
  have r (x) : Stave.Rich (e.gear w.1) (e.nom x) (e.stave w.1 x) :=
    c.quality.rich (spectator x)
  refine latchLaw ((r v).pen _) ((r v').pen _) m ?_
  use 0
  change 0 ∈ Rotate.offsets (e.stave w.1 v)
  unfold Rotate.offsets
  cases (e.stave w.1 v).tiled
  · trivial
  · refine ⟨0, IntK.zero, ?_⟩
    rw [sub_zero, (r v).port]
    exact ⟨le_rfl, c.valid.port_pos.le⟩

namespace Station
variable (s : Station)

theorem latch {v v' t z} (j : s.e.group.Jump v v' t z) :
    LatchLaw s.g (s.f v) (s.f v') (Iso.az t z) :=
  latchVenue s.ok s.w j

/-! ## Wing and strip notation -/

abbrev stave := s.e.stave s.w.1
abbrev mast := s.e.mast s.w.1
abbrev glass := s.e.glass s.w.1
abbrev tau := s.e.leaf.tau s.w.1
abbrev V := Unit → K
abbrev b := s.g.b

theorem cell : AtCell s.e.group s.e.y s.e.leaf (s.e.lobby .now) s.nom s.w.1 s.g
    s.stave s.glass s.mast :=
  s.ok.active s.w

theorem valid : s.g.Valid := s.cell.valid

theorem rich (v) : Wing.Rich s.g (s.nom v) (s.f v) :=
  (s.cell.quality.rich (spectator v)).pen s.w.2

theorem md (v) : Mast.Legal s.g (s.stave v) (s.mast v) :=
  s.cell.mast.legal (spectator v)

theorem quality : Wing.Quality s.g (fun v : V => s.f (v ())) :=
  s.cell.quality.wing s.w.2

theorem varies : Wing.Varies s.g (fun v : V => s.nom (v ())) (fun v => s.f (v ())) :=
  s.cell.quality.varies s.w.2

theorem b_pos : 0 < s.b := s.scales.1

theorem coarse : 0 < s.b ∧ 1e12 * s.b < s.B := ⟨s.b_pos, s.scales.2.1⟩

theorem B_pos : 0 < s.B := by karith [s.coarse]

/-- Our fixed illumination offset, the center of the working band. -/
def z := s.g.port / 2

variable {v : K}

theorem band_mono {a b c d} (lo : a ≤ b) (hi : c ≤ d) :
    s.g.band b c ⊆ s.g.band a d := by
  unfold Stave.Gear.band
  split
  · rintro x ⟨k, h, l, r⟩
    have p := s.valid.port_pos.le
    exact ⟨k, h, (mul_le_mul_of_nonneg_right lo p).trans l,
      r.trans (mul_le_mul_of_nonneg_right hi p)⟩
  · exact fun _ h => h

theorem z_window : s.z ∈ s.g.window := by
  unfold Stave.Gear.window Stave.Gear.band
  split
  · unfold z
    refine ⟨0, IntK.zero, ?_, ?_⟩ <;> karith [s.valid.port_pos]
  · trivial

theorem z_band : s.z ∈ s.g.band (-1) 1 :=
  s.band_mono (a := -1) (b := -19/20) (c := 19/20) (d := 1)
    (by karith []) (by karith []) s.z_window

/-! ## Fields on joint `(v, q)`-space -/

abbrev L := K × Launch K
abbrev Q := K × Coord K
abbrev launch (q : Q) : L := (q.1, q.2.1)
abbrev Lit (q : Q) := (s.f q.1).Lit q.2
abbrev canvas (q : Q) := (s.f q.1).canvas q.2
abbrev shine (p : L) := (s.f p.1).shine p.2
abbrev theta (p : L) := (s.f p.1).theta p.2

abbrev pos (q : Q) : Z := (q.1, (s.f q.1).chart.pos q.2)
abbrev enter (z : K) (q : Q) : Q := (q.1, (s.f q.1).enter z q.2)
abbrev leave (z : K) (q : Q) : Q := (q.1, (s.f q.1).leave z q.2)
abbrev send (z : K) (q : Q) := (s.f q.1).send z q.2

abbrev hit (z : K) (q : Q) := s.pos (s.enter z q)
abbrev Y := s.hit s.z
abbrev share (j : Branch) (x : Z) := (s.f x.1).chart.share j x.2
abbrev back (j : Branch) (x : Z) : Q := (x.1, (s.f x.1).chart.back j x.2)
abbrev pad (x : Z) := (s.f x.1).chart.pad x.2

/-! ### Widths -/

variable [ArcTheory]
open Stave (Mild)

theorem mild_spec : Mild spectator :=
  Mild.pi fun _ => Mild.id

variable {A A' : Type} [Arcs A] [Reps A A']

theorem restrictV {D D' : Type} [Sub D] [Prices D] [Arcs D] [Reps D D']
    {p} {g : V × D → A} (h : UniformZ p g) :
    UniformZ p (fun q : K × D => g (spectator q.1, q.2)) := by
  refine h.comp ((UniformZ.pi fun _ => UniformZ.id.fst).pair UniformZ.id.snd) ?_
  rintro x y ⟨r, e, pr⟩
  exact ⟨r, e, fun _ => pr.fst, pr.snd⟩

theorem canvas_width : UniformZ s.b s.canvas :=
  restrictV s.quality.canvas

theorem shine_width : UniformZ s.b s.shine :=
  restrictV s.quality.shine

theorem theta_width : UniformZ s.b s.theta :=
  restrictV s.quality.theta

theorem pad_width : UniformZ s.b s.pad :=
  restrictV s.quality.chart.pad

theorem share_width (j) : UniformZ s.b (s.share j) :=
  restrictV (s.quality.chart.share j)

theorem pos_width : UniformZ s.b s.pos :=
  UniformZ.id.fst.pair (restrictV s.quality.chart.pos)

theorem back_width (j) : UniformZ s.b (s.back j) :=
  UniformZ.id.fst.pair (restrictV (s.quality.chart.back j))

theorem send_strip : Wing.Strip s.g (Function.uncurry s.send) :=
  mild_spec.prodLeft.pre_strip s.b_pos.le s.varies.send

private theorem attachV {F : K × V × Coord K → A} (h : Wing.Strip s.g F) :
    Wing.Strip s.g (fun x : K × Q => (x.2.1, F (x.1, spectator x.2.1, x.2.2))) :=
  have d := mild_spec.prodLeft.pre_strip s.b_pos.le h
  ⟨LiftsOn.id.snd.fst.pair d.lifts,
   fun _ _ => Hol.id.snd.fst.pair (d.hol ..)⟩

theorem enter_strip : Wing.Strip s.g (Function.uncurry s.enter) :=
  s.attachV s.varies.enter

theorem leave_strip : Wing.Strip s.g (Function.uncurry s.leave) :=
  s.attachV s.varies.leave

theorem hit_strip : Wing.Strip s.g (Function.uncurry s.hit) :=
  s.attachV s.varies.hit

theorem freeze {F : K × Q → A} (h : Wing.Strip s.g F) (z : K) :
    UniformZ s.b (fun q => F (z, q)) :=
  ⟨h.lifts.comp ((LiftsOn.const z).pair LiftsOn.id) (fun _ _ => trivial),
   fun q => (h.hol z q).comp ((Hol.const _).pair Hol.id) (fun _ h => ⟨mem_disc_self, h⟩)⟩

theorem Y_width : UniformZ s.b s.Y := s.freeze s.hit_strip s.z

/-! ### Unit-interval masks -/

open Stave (Bright)
open SlotAperture

/-- Range for masks. -/
abbrev range01 := Set.Icc (0 : K) 1

structure Mask {X X' : Type} [Prices X] [Arcs X] [Reps X X'] [Sub X]
    (b : ℝ) (f : X → K) : Prop extends UniformZ b f where
  mem (x) : f x ∈ range01

theorem speck {x} (h : High 0 x) : -1/1000 < x ∧ x < (1/1000 : K) :=
  have b : Bright (1 / 1000) := Bright.milli le_rfl
  ⟨by karith [b.gt_high h.neg], b.gt_high h⟩

namespace Mask
variable {X X' : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Reps X X'] [Cart X]
  {F G : X → K} {b b' : ℝ} {x y : X}

theorem price (h : Mask b F) (x) : Price 0 (F x) := price_of_mem (h.mem x)

theorem change (h : Mask b F) (d : High b (y - x)) : High 0 (F y - F x) := by
  simpa only [zero_add, sub_self] using
    (h.hol x).high_sub_disc (fun y _ => h.price y) d mem_disc_self d

theorem drift (h : Mask b F) (d : High b (y - x)) :
    -1/1000 < F y - F x ∧ F y - F x < 1/1000 :=
  speck (h.change d)

theorem mono (h : Mask b F) (e : b ≤ b') : Mask b' F :=
  ⟨h.toUniformZ.mono' e, h.mem⟩

theorem mul (f : Mask b F) (g : Mask b G) : Mask b (fun x => F x * G x) :=
  ⟨f.toUniformZ.smul g.toUniformZ, fun x => mul_mem (f.mem x) (g.mem x)⟩

theorem complement (f : Mask b F) : Mask b (fun x => 1 - F x) :=
  ⟨⟨(LiftsOn.const 1).sub f.lifts, fun x => (Hol.const 1).sub (f.hol x)⟩, fun x => by
    obtain ⟨l, r⟩ := f.mem x
    exact ⟨by karith [r], by karith [l]⟩⟩

theorem fade [ElemTheory] (f : Mask b F) {a c} (e : 1/1000 ≤ c - a) :
    Mask b (fun x => ramp a c (F x)) :=
  ⟨(uniform_ramp (Bright.milli e).low).comp f.toUniformZ (fun _ _ d => f.change d),
   fun _ => ramp_mem ..⟩

variable {D D' : Type} [Sub D] [Prices D] [Arcs D] [Reps D D']

theorem comp {g : D → X} (f : Mask b F) (h : UniformZ b' g)
    (m : ∀ x, Set.MapsTo g (disc b' x) (disc b (g x))) :
    Mask b' (fun x => F (g x)) :=
  ⟨f.toUniformZ.comp h m, fun _ => f.mem _⟩

theorem keep (f : Mask b F) (d : High b (y - x)) (h : Bright (F x)) : Bright (F y) :=
  h.congr (f.change d)

end Mask

theorem canvas_ok : Mask s.b s.canvas :=
  ⟨s.canvas_width, fun q => (s.rich q.1).aperture.canvas q.2⟩

theorem shine_ok : Mask s.b s.shine :=
  ⟨s.shine_width, fun p => (s.rich p.1).aperture.shine p.2⟩

theorem pad_ok : Mask s.b s.pad :=
  ⟨s.pad_width, fun x => (s.rich x.1).chart.pad x.2⟩

theorem share_ok (j) : Mask s.b (s.share j) :=
  ⟨s.share_width j, fun x => (s.rich x.1).chart.share j x.2⟩

theorem χ_ok : Mask (1e6 * s.B) s.χ := ⟨s.route.uniform, s.route.range⟩
theorem waste_ok : Mask (1e6 * s.B) s.r.waste := ⟨s.manifest.ok.uniform, s.manifest.ok.range⟩

theorem launch_high {p} {q q' : Q} (d : High p (q' - q)) :
    High p (launch q' - launch q) := d.fst.pair d.snd.fst

theorem Mask.onLaunch {p F} (f : Mask p F) : Mask p (fun q => F (launch q)) :=
  f.comp (UniformZ.id.fst.pair UniformZ.id.snd.fst) (fun _ _ => launch_high)

/-! ### Small motions -/

variable {q q' : Q} {p : ℝ}

theorem lit_canvas (h : 0 < s.canvas q) : s.Lit q := by
  unfold Lit Wing.Lit
  rw [(s.rich _).aperture.light h]
  exact Stave.bright_one

theorem motion (h : s.Lit q) (e : s.b ≤ p) (d : High p (q' - q)) :
    s.Lit q' ∧ High (p - s.b) (s.pos q' - s.pos q) ∧
    High (p - s.P - s.b) (s.theta (launch q') - s.theta (launch q)) := by
  obtain ⟨r, gt, hr⟩ := d
  have pr : Price r ((spectator q'.1, q'.2) - (spectator q.1, q.2)) :=
    ⟨fun _ => hr.fst, hr.snd⟩
  have m := s.varies.motion (v := spectator q.1) h (pr.high (e.trans_lt gt)) pr
  refine ⟨m.lit, ?_, m.theta.high (by karith [gt])⟩
  exact (hr.fst.high (by karith [gt, s.b_pos])).pair (m.pos.high (by karith [gt]))

theorem light_stays (h : s.Lit q) (d : High s.b (q' - q)) : s.Lit q' :=
  (s.motion h le_rfl d).1

theorem lit_enter (z q) : s.Lit (s.enter z q) ↔ s.Lit q := (s.rich _).lit_enter ..
theorem lit_leave (z q) : s.Lit (s.leave z q) ↔ s.Lit q := (s.rich _).lit_leave ..

theorem enter_leave (z q) : s.enter z (s.leave z q) = q :=
  Prod.ext rfl ((s.rich q.1).diagram.enter_leave ..)

theorem leave_enter (z q) : s.leave z (s.enter z q) = q :=
  Prod.ext rfl ((s.rich q.1).diagram.leave_enter ..)

theorem skew (z q) : Price (s.P - s.b) (s.enter z q - q) := by
  change Price _ (q.1 - q.1, (s.f _).enter z q.2 - q.2)
  rw [sub_self, Wing.enter, add_sub_cancel_left]
  exact ⟨Price.zero, (s.rich _).diagram.skew ..⟩

theorem enter_near (z q) : High (s.P - 2 * s.b) (s.enter z q - q) :=
  (s.skew z q).high (by karith [s.b_pos])

theorem leave_near (z q) : High (s.P - 2 * s.b) (s.leave z q - q) := by
  simpa only [s.enter_leave] using (s.enter_near z (s.leave z q)).sub_symm

theorem hit_near (h : s.Lit q) (z) : High (s.P - 3 * s.b) (s.hit z q - s.pos q) :=
  (s.motion h (by karith [s.wide]) (s.enter_near z q)).2.1.mono (by karith)

private theorem iso_high {F : Q → Q} (reg : UniformZ s.b F)
    (h : ∀ q, High (s.P - 2*s.b) (F q - q)) (e : s.b ≤ p) (d : High p (q' - q)) :
    High p (F q' - F q) := by
  have t := ((reg.hol q).sub Hol.id).high_sub_disc (fun q _ => (h q).price)
    (d.mono e) mem_disc_self d
  rw [sub_sub_sub_comm] at t
  simpa only [sub_add_cancel] using (t.mono (by karith [s.wide])).add d

theorem enter_high (z) (e : s.b ≤ p) (d : High p (q' - q)) :
    High p (s.enter z q' - s.enter z q) :=
  s.iso_high (s.freeze s.enter_strip z) (s.enter_near z) e d

theorem leave_high (z) (e : s.b ≤ p) (d : High p (q' - q)) :
    High p (s.leave z q' - s.leave z q) :=
  s.iso_high (s.freeze s.leave_strip z) (s.leave_near z) e d

theorem Y_high (h : s.Lit q) (e : s.b ≤ p) (d : High p (q' - q)) :
    High (p - s.b) (s.Y q' - s.Y q) :=
  (s.motion ((s.lit_enter ..).mpr h) e (s.enter_high s.z e d)).2.1

theorem Y_near (h : s.Lit q) : High (s.P - 3 * s.b) (s.Y q - s.pos q) :=
  s.hit_near h _

theorem Y_bright (h : s.Lit q) : Bright (s.pad (s.Y q)) := (s.rich _).bright_pad h _

theorem hit_pad (h : 0 < s.canvas q) (z) : 0.99 ≤ s.pad (s.hit z q) := by
  have h' : High 0 (s.pad (s.hit z q) - 1) := (s.rich _).canvas_pad h z
  karith [speck h']

theorem Y_pad (h : 0 < s.canvas q) : 0.99 ≤ s.pad (s.Y q) := s.hit_pad h _

/-! ## Inverse branches -/

abbrev pull (j : Branch) (x : Z) := s.leave s.z (s.back j x)

/-- Bright enough for a local joint branch of the inverse of `Y`. -/
abbrev Sees (j : Branch) (x : Z) := Bright (s.pad x) ∧ Bright (s.share j x)

variable {x x' : Z} {j : Branch}

theorem sum_share (h : Bright (s.pad x)) : ∑ j, s.share j x = 1 :=
  (s.rich _).chart.sum_share h.pos

theorem sees (h : Bright (s.pad x)) : ∃ j, s.Sees j x := by
  by_contra e
  have small (j) : s.share j x ≤ 1/1000 :=
    le_of_not_ge fun g => e ⟨j, h, Bright.milli g⟩
  have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => small j)
  rw [s.sum_share h] at t
  simp only [Finset.sum_const, Finset.card_univ, Branch, Fintype.card_fin, nsmul_eq_mul] at t
  norm_num at t

theorem sees_disc (h : s.Sees j x) (d : High s.b (x' - x)) : s.Sees j x' :=
  ⟨s.pad_ok.keep d h.1, (s.share_ok j).keep d h.2⟩

theorem inverse (h : Bright (s.pad x)) (g : 0 < s.share j x) :
    s.Lit (s.pull j x) ∧ s.Y (s.pull j x) = x := by
  unfold pull
  constructor
  · rw [s.lit_leave]
    change Bright ((s.f _).chart.light ((s.f x.1).chart.back j x.2))
    rw [(s.rich _).chart.light_back h.pos g]
    exact h
  · rw [Y, hit, s.enter_leave]
    exact Prod.ext rfl ((s.rich _).chart.pos_back h.pos g)

theorem sees_inverse (h : s.Sees j x) : s.Lit (s.pull j x) ∧ s.Y (s.pull j x) = x :=
  s.inverse h.1 h.2.pos

theorem back_high (h : s.Sees j x) (e : s.b ≤ p) (d : High p (x' - x)) :
    High (p - s.b) (s.back j x' - s.back j x) := by
  refine (d.fst.mono (by karith [s.b_pos])).pair ?_
  have t {y : Z} (r : y ∈ disc s.b x) {v} (g : Price 0 v) :
      Price (-s.b) (difZ (fun x => (s.back j x).2) y v) :=
    let hy := s.sees_disc h r
    mild_spec.prodLeft.rate (s.quality.chart.back j) y
      (fun a => s.quality.chart.dif_back hy.1.pos hy.2.pos a) g
  rw [sub_eq_neg_add]
  exact (((s.back_width j).hol x).snd.high_sub_of_difZ
    (fun _ hy _ g => t hy g) (d.mono e) mem_disc_self d)

theorem pull_high (h : s.Sees j x) (e : 2*s.b ≤ p) (d : High p (x' - x)) :
    High (p - s.b) (s.pull j x' - s.pull j x) :=
  s.leave_high _ (by karith [e]) (s.back_high h (by karith [e, s.b_pos]) d)

theorem pull_lifts (j) : Lifts (s.pull j) :=
  (s.freeze s.leave_strip s.z).lifts.comp (s.back_width j).lifts (fun _ _ => trivial)

theorem pull_hol (h : s.Sees j x) (e : 2*s.b ≤ p) : Hol (s.pull j) (disc p x) := by
  have e' : s.b ≤ p := by karith [e, s.b_pos]
  exact ((s.freeze s.leave_strip s.z).hol _).comp (((s.back_width j).mono' e').hol x)
    (fun _ hy => (s.back_high h e' hy).mono (by karith [e]))

/-! ### Deck for the fixed-offset chart -/

variable {a a' : Coord K}

theorem Y_mate (h : (s.f v).Lit a) (h' : (s.f v).Lit a')
    (eq : (s.f v).hit s.z a = (s.f v).hit s.z a') : (s.f v).Mate a a' := by
  let r := s.rich v
  have l := (r.lit_enter s.z _).mpr h
  have l' := (r.lit_enter s.z _).mpr h'
  have m := (r.twins ⟨l, l', l.pos, l'.pos, eq⟩).leave
    (show IntK (s.z - s.z) by rw [sub_self]; exact IntK.zero)
  rwa [r.diagram.leave_enter, r.diagram.leave_enter] at m

/-! ## Aperture and lighting -/

theorem unit3 : Wing.unit 3 = (0, 1) := by
  unfold Wing.unit
  refine Prod.ext ?_ (by simp)
  funext i
  change (if i.castSucc = 3 then (1:K) else 0) = 0
  exact ite_eq_right (by fin_cases i <;> decide)

variable {z : K}

abbrev frame (v z a) := knot s.e s.w v z a

theorem knot_plus (hz : z ∈ s.g.band (-1) 1) (h : (s.f v).Lit a) :
    (s.frame v z a).plus = difZ ((s.f v).hit z) a (0, 1) := by
  have d := ((s.rich v).smooth.hit.holAt _).difZ_comp
    ((HolAt.const z).pair (HolAt.id (x := a))) (0, 1)
  rw [(HolAt.const z).difZ_pair HolAt.id, difZ_const, difZ_id] at d
  funext i
  change (s.f v).frame 0 z a i 3 = _
  rw [((s.rich v).posed hz h).frame_last i]
  rw [Wing.jac, Matrix.of_apply, Wing.direction, unit3]
  dsimp only
  rw [difZ_dir_zero]
  exact congrFun d.symm i

theorem zero_band : 0 ∈ s.g.band (-1) 1 := by
  unfold Stave.Gear.band
  split
  · refine ⟨0, IntK.zero, ?_, ?_⟩ <;> karith [s.valid.port_pos]
  · trivial

theorem knot_plus_zero (h : (s.f v).Lit a) :
    (s.frame v 0 a).plus = difZ (s.f v).chart.pos a (0, 1) := by
  have e : (s.f v).hit 0 = (s.f v).chart.pos := by
    funext q
    rw [Wing.hit, (s.rich v).diagram.enter_zero]
  rw [s.knot_plus s.zero_band h, e]

variable {m : K4}

theorem knot_low (hz : z ∈ s.g.band (-1) 1) (h : 0 < s.canvas (v, a))
    (hm : ExactPrice 0 m) (g : (s.glass v).χH ((s.f v).chart.pos a, m) = 1) :
    Low (2*s.b) ((s.frame v z a).amp m) := by
  have l := s.lit_canvas h
  have e := (s.rich v).aperture.light h
  have g' : 1/4 ≤ (s.f v).chart.pad ((s.f v).chart.pos a) := by
    rw [(s.rich v).chart.pad_at l.pos, e]
    karith []
  have low := (s.cell.deserves.test (spectator v)).low (some s.w.2) _ _
    (hm.low.mono s.b_pos.le) (ne_zero_of_eq_one g) g'
  change Low _ (Pen.Glass.speed s.tau (s.nom v) (s.stave v) (some s.w.2)
    ((s.stave v).wing s.w.2 |>.chart.pos a) m) at low
  rw [Pen.Glass.speed, Pen.Glass.V_pos (s.rich v |>.chart) l.pos,
      ← s.knot_plus_zero l, dotProduct_neg] at low
  change Low _ ((s.frame v 0 a).amp m) at low
  have small : Price (0 + (s.P-10*s.b))
      ((s.frame v 0 a).amp m - (s.frame v z a).amp m) := by
    rw [KnotFrame.amp, KnotFrame.amp, neg_sub_neg, ← dotProduct_sub]
    exact Price.sum fun i _ => (hm.price i).mul (((s.rich v).posed hz l).frame_small i 3)
  simpa only [sub_sub_cancel] using low.sub (small.high (by karith [s.wide]))

theorem highSelf {D : Type} [AddCommGroup D] [Prices D] [PriceGroup D]
    (x : D) : High p (x - x) := mem_disc_self

theorem room_lower : 1e6 * s.B ≤ s.room := by karith [s.scales]
theorem room_upper : s.room ≤ s.P - 3 * s.b := by karith [s.scales]

theorem lamp (i : Pen.Glass.Ix) {x : K4} (hm : ExactPrice 0 m)
    (h : NearZ (x, m) {q | (s.glass v).χ i q = 1}) :
    Set.EqOn ((s.glass v).χ i) (fun _ => 1) (disc s.room (x, m)) := by
  have c := (s.cell.deserves.χ i).hol (spectator v) x m (hm.low.mono s.b_pos.le)
  have e : 1000 * s.g.b ≤ s.room := by karith [s.coarse, s.room_lower]
  have map : Set.MapsTo (fun q => (spectator v, q)) (disc s.room (x, m))
      (disc (1000*s.g.b) (spectator v, x, m)) :=
    fun _ d => (highSelf _).pair (High.mono d e)
  have t := c.comp ((Hol.const _).pair Hol.id) map
  dsimp only [spectator, Function.uncurry] at t
  exact t.eqOn_disc_of_eventuallyEq (Hol.const _) h

theorem aperture (hz : z ∈ s.g.band (-1) 1) (sh : 0.05 ≤ s.shine (v, a.1))
    (ha : 0.05 ≤ s.canvas (v, a)) :
    Aperture s.e s.w v z a s.r.waste := by
  have t := s.manifest.apron s.w hz sh ha
  refine ⟨t, ⟨?_, t.low⟩, fun _ d => s.lamp (some s.w.2) t.exactPrice t.hard d⟩
  have p : Price 0 (Pi.single 0 1 : K4) := by
    intro i
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact p.mono (by karith [s.b_pos])

theorem at_query {x : K4} {P} (h : ((v, x), P) ∈ s.r.query)
    (hz : z ∈ s.g.band (-1) 1) (sh : 0.05 ≤ s.shine (v, a.1)) (ha : 0.05 ≤ s.canvas (v, a))
    (d : High s.room (((s.f v).hit z a, m) - (x, ray s.e v x P))) :
    0.9 ≤ s.canvas (v, a) ∧ NearZ ((s.f v).hit z a, m) {q | (s.glass v).χH q = 1} ∧
      Low (2 * s.b) ((s.frame v z a).amp m) := by
  have ca : 0 < s.canvas (v, a) := by karith [ha]
  have dx : High (1e6 * s.B) (s.hit z (v, a) - (v, x)) :=
    (highSelf _).pair (d.fst.mono s.room_lower)
  have w : s.r.waste (s.hit z (v, a)) < 0.92 := by
    karith [(s.manifest.ok.query h).2, s.waste_ok.drift dx]
  have pd : 0.24 ≤ s.pad (v, x) := by
    karith [s.hit_pad ca z, s.pad_ok.drift (dx.mono (by karith [s.coarse]))]
  have ex := s.manifest.ok.ray_exact h
  have t := s.lamp (some s.w.2) ex (s.manifest.hard s.w h pd)
  refine ⟨(s.manifest.apron s.w hz sh ha).clean w, ⟨s.room, fun _ g => ?_⟩, ?_⟩
  · exact t (High.sub_trans g d)
  · have dm : High s.room (ray s.e v x P - m) := d.snd.sub_symm
    have em : ExactPrice 0 m := by
      simpa only [sub_sub_cancel] using ex.sub (dm.mono (by karith [s.room_lower, s.B_pos]))
    refine s.knot_low hz ca em (t ?_)
    have p := (s.hit_near (s.lit_canvas ca) z).mono s.room_upper
    have dy : High s.room ((s.f v).chart.pos a - (s.f v).hit z a) := p.snd.sub_symm
    have dy' : High s.room (((s.f v).chart.pos a, m) - ((s.f v).hit z a, m)) :=
      dy.pair (highSelf m)
    exact dy'.sub_trans d

/-! ## Workspace

For safety we put a cutoff on "debt": an integral along the whole
launch. If the cutoff is nonzero, no high-canvas point on the launch
can have high penalty `χ`; otherwise even the debt from a tiny interval
would break the bank. To stay deck-invariant, we only count debt
from the part of the launch with canvas above the flashing threshold.
-/

def toll (q : Q) := ramp 0.105 0.110 (s.canvas q) * s.χ (s.pos q)
abbrev point (l : L) (t : K) : Q := (l.1, l.2, t)
abbrev M := mon (-s.B)

def debt (l : L) : K := ∫ᶻ t in (-s.M)..s.M, s.toll (point l t)

def glow (l : L) : K :=
  ramp 0.92 0.98 (s.shine l) * (1 - ramp 0 (mon (4e6*s.B)) (s.debt l))

variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]

theorem toll_on (h : s.toll q ≠ 0) : 0.105 < s.canvas q :=
  lt_of_ramp (left_ne_zero_of_mul h) (by karith [])

theorem toll_ok : Mask (2e6*s.B) s.toll := by
  have m := s.canvas_ok.fade (a := 0.105) (c := 0.110) (by karith [])
  have e : s.b ≤ 2e6*s.B := by karith [s.coarse]
  refine ⟨⟨m.lifts.mul (s.χ_ok.lifts.comp s.pos_width.lifts (fun _ _ => trivial)), ?_⟩,
    fun q => mul_mem (m.mem _) (s.χ_ok.mem _)⟩
  intro q
  by_cases h : s.Lit q
  · refine ((m.mono e).hol q).mul ?_
    refine (s.χ_ok.hol (s.pos q)).comp ((s.pos_width.mono' e).hol q) ?_
    intro q' d
    exact (s.motion h e d).2.1.mono (by karith [s.coarse])
  · refine (Hol.const 0).congr (fun q' d => Eq.symm ?_)
    by_contra n
    have l := s.lit_canvas (lt_trans (by karith []) (s.toll_on n))
    exact h (s.light_stays l (High.sub_symm (High.mono d e)))

theorem toll_line (l) : Lifts (fun t => s.toll (point l t)) :=
  s.toll_ok.lifts.comp
    ((LiftsOn.const _).pair ((LiftsOn.const _).pair LiftsOn.id)) (fun _ _ => trivial)

theorem debt_width : UniformZ (2e6*s.B) s.debt := by
  constructor
  · exact LiftsOn.integralZ_finite (s.toll_ok.lifts.comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)) (fun _ _ => trivial))
  · intro l
    refine hol_integralZ ?_ (fun l _ => (s.toll_line l).integrableZ _)
    intro t _
    refine (s.toll_ok.hol (point l t)).comp (Hol.id.fst.pair (Hol.id.snd.pair (Hol.const _))) ?_
    intro l' d
    exact (High.fst d).pair ((High.snd d).pair (highSelf _))

theorem debt_price (l) : Price (-s.B) (s.debt l) := by
  have m : Price (-s.B) (boxZ (-s.M) s.M).mass := by
    rw [boxZ_mass_k]
    exact (Price.mon _).sub (Price.mon _).neg
  have p := price_integralZ_finite m ((s.toll_line l).mono (Set.subset_univ _))
    (fun _ _ => s.toll_ok.price _)
  simpa only [add_zero, debt] using p

theorem glow_ok : Mask (1e8*s.B) s.glow := by
  have m := s.shine_ok.fade (a := 0.92) (c := 0.98) (by karith [])
  have e : 2e6*s.B ≤ 1e8*s.B := by karith [s.B_pos]
  have lo : Low (4e6*s.B) (mon (4e6*s.B) - 0) := by
    rw [sub_zero]
    exact (ExactPrice.mon _).low
  refine (m.mono (by karith [s.coarse])).mul (Mask.complement ⟨?_, fun _ => ramp_mem ..⟩)
  refine (uniform_ramp lo).comp (s.debt_width.mono' e) ?_
  intro l l' d
  exact ((s.debt_width.hol l).high_sub_disc (fun _ _ => s.debt_price _)
    (High.mono d e) mem_disc_self d).mono (by karith [s.B_pos])

variable {l l' : L} {v' t : K}

theorem glow_shine (h : s.glow l ≠ 0) : 0.92 ≤ s.shine l :=
  (lt_of_ramp (left_ne_zero_of_mul h) (by karith [])).le

private theorem glow_congr (sh : s.shine l' = s.shine l)
    (h : ∀ t, s.toll (point l t) ≠ 0 ∨ s.toll (point l' t) ≠ 0 →
      s.canvas (point l' t) = s.canvas (point l t) ∧
      s.χ (s.pos (point l' t)) = s.χ (s.pos (point l t))) :
    s.glow l' = s.glow l := by
  have eq : (fun t => s.toll (point l' t)) = fun t => s.toll (point l t) := by
    funext t
    by_cases g : s.toll (point l t) ≠ 0 ∨ s.toll (point l' t) ≠ 0
    · unfold toll
      rw [(h t g).1, (h t g).2]
    · push Not at g
      rw [g.1, g.2]
  unfold glow debt
  rw [eq, sh]

theorem flash_toll (sh : 1/2 ≤ s.shine (launch q)) (g : s.toll q ≠ 0) :
    Rotate.Flash (s.f q.1) q.2 :=
  ⟨sh, le_trans (by karith []) (s.toll_on g).le⟩

theorem glow_jumps (j : s.e.group.Jump v v' t z)
    (h : Latch (s.f v) (s.f v') (Iso.az t z) a a') :
    s.glow (v', a'.1) = s.glow (v, a.1) := by
  let w := s.latch j
  refine s.glow_congr (w.paired h).patch.shine ?_
  intro y g
  have h' := w.along (s := y) h (g.imp
    (fun k => s.flash_toll h.left.shine k)
    (fun k => s.flash_toll h.right.shine k))
  refine ⟨(w.paired h').patch.canvas, ?_⟩
  change s.χ (v', (s.f v').chart.pos _) = _
  rw [h'.pos, s.route.jumps j]

theorem lit_toll (h : s.toll q ≠ 0) : s.Lit q :=
  s.lit_canvas (lt_trans (by karith []) (s.toll_on h))

theorem flipMate (h : (s.f v).Mate a a') : (s.f v).Mate a' a :=
  ⟨h.right, h.left, h.same.right, h.same.left, h.same.pos.symm⟩

theorem glow_mate (h : (s.f v).Mate a a') :
    s.glow (v, a.1) = s.glow (v, a'.1) := by
  have r := s.rich v
  refine s.glow_congr (r.twins h).shine ?_
  intro y g
  have m : (s.f v).Mate (a.1, y) (a'.1, y) := by
    rcases g with k | k
    · exact s.flipMate ((r.twins (s.flipMate h)).along (s.lit_toll k))
    · exact (r.twins h).along (s.lit_toll k)
  exact ⟨(r.twins m).canvas, congrArg (fun x => s.χ (v, x)) m.same.pos⟩

/-- Mass in any inner interval contributes. -/
private theorem lower_box {f : K → K} (hf : Lifts f) (hn : ∀ t, 0 ≤ f t) {a b c d k}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (h : ∀ t ∈ Set.Icc b c, k ≤ f t) :
    (c-b)*k ≤ integralZ (boxZ a d) f := by
  have bound {x y k} (e : x ≤ y) (h : ∀ t ∈ Set.Icc x y, k ≤ f t) :
      (y-x)*k ≤ integralZ (boxZ x y) f := by
    have e' : 0 ≤ (boxZ x y).mass := by rw [boxZ_mass_k]; exact sub_nonneg.mpr e
    have r := integralZ_mono_finite e' (LiftsOn.const k) (hf.mono (Set.subset_univ _))
      (by rw [boxZ_set_k, Set.uIcc_of_le e]; exact h)
    rw [integralZ_const_boxZ, Cart.content_k] at r
    exact r
  have split (x y z) :
      integralZ (boxZ x y) f + integralZ (boxZ y z) f = integralZ (boxZ x z) f :=
    boxZ_add_k (hf.mono (Set.subset_univ _))
  karith [bound bc h, bound ab (fun t _ => hn t), bound cd (fun t _ => hn t),
    split a b c, split a c d]

/-- At high toll there's enough debt to turn off the launch. -/
theorem glow_dark (h : 0.9 ≤ s.toll q) : s.glow (launch q) = 0 := by
  let t := q.2.2
  let m := mon (4e6*s.B)
  let u := t + (m + m)
  have m0 : 0 < m := mon_pos _
  have tu : t ≤ u := by unfold u; karith [m0]
  have hm : High (2e6*s.B) m := (Price.mon _).high (by karith [s.B_pos])
  have d : High (2e6*s.B) (u-t) := by
    rw [show u-t = m+m by unfold u; karith]
    exact hm.add hm
  have ht : High (-s.B) t :=
    have l := s.lit_toll (q := q) (by karith [h])
    ((s.rich _).aperture.extent l).high (by karith [s.coarse])
  have hu : High (-s.B) u :=
    ht.add ((hm.add hm).mono (by karith [s.B_pos]))
  have bd (y) (hy : y ∈ Set.Icc t u) : 1/2 ≤ s.toll (point (launch q) y) := by
    have dy : High (2e6*s.B) (y-t) := d.of_abs_le (by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr tu)]
      karith [hy.2])
    have p : High (2e6*s.B) (point (launch q) y - q) :=
      (highSelf _).pair ((highSelf _).pair dy)
    karith [s.toll_ok.drift p, h]
  have cost : m ≤ s.debt (launch q) := by
    rw [show m = (u-t)*(1/2) by unfold u; karith]
    exact lower_box (s.toll_line _) (fun y => (s.toll_ok.mem _).1)
      (abs_lt.mp ht.abs_lt_mon).1.le tu (abs_lt.mp hu.abs_lt_mon).2.le bd
  rw [glow, ramp_eq_one m0 cost, sub_self, mul_zero]

private theorem safe {x} (h : s.χ x < 1) : x ∈ s.r.safe :=
  by_contra fun g => h.ne (s.route.safe g)

theorem glow_safe (h : s.glow (launch q) ≠ 0) (ha : 0.116 ≤ s.canvas q) (z) :
    s.pos q ∈ s.r.safe ∧ s.hit z q ∈ s.r.safe := by
  have low : s.χ (s.pos q) < 0.9 := by
    have g : s.toll q < 0.9 := lt_of_not_ge fun b => h (s.glow_dark b)
    rw [toll, ramp_eq_one _ (by karith [ha]), one_mul] at g
    · exact g
    · karith []
  have d := s.hit_near (s.lit_canvas (q := q) (by karith [ha])) z
  exact ⟨s.safe (by karith [low]), s.safe (by
    karith [low, s.χ_ok.drift (d.mono (by karith [s.wide]))])⟩

theorem full_glow (h : 0.98 ≤ s.shine l)
    (ok : ∀ t, 0.05 ≤ s.canvas (point l t) → s.χ (s.pos (point l t)) = 0) :
    s.glow l = 1 := by
  have e : (fun t => s.toll (point l t)) = fun _ => 0 := by
    funext t
    by_contra n
    have k := s.toll_on n
    exact n (by rw [toll, ok t (by karith [k]), mul_zero])
  have d : s.debt l = 0 := by rw [debt, e, integralZ_zero]
  rw [glow, ramp_eq_one (by karith []) h, d, ramp_eq_zero (mon_pos _) le_rfl, sub_zero, mul_one]

theorem through_pos (l : s.Lit q) (h : s.pos q ∈ s.set.thru s.w) :
    s.glow (launch q) = 1 ∧ 0.9 ≤ s.canvas q := by
  obtain ⟨a, e, sh, ca, ok⟩ := s.route.thru s.w h
  have la := s.lit_canvas (q := (q.1, a)) (lt_of_lt_of_le (by karith []) ca)
  have m : (s.f q.1).Mate q.2 a := ⟨l, la, l.pos, la.pos, e.symm⟩
  exact ⟨(s.glow_mate m).trans (s.full_glow sh ok),
    ca.trans_eq ((s.rich _).twins m).canvas.symm⟩

theorem through_Y (l : s.Lit q) (h : s.Y q ∈ s.set.thru s.w) :
    0.995 ≤ s.glow (launch q) ∧ 0.895 ≤ s.canvas q := by
  obtain ⟨g, c⟩ := s.through_pos ((s.lit_enter s.z q).mpr l) h
  have d := s.enter_near s.z q
  constructor
  · karith [s.glow_ok.drift ((launch_high d).mono (by karith [s.wide])), g]
  · karith [s.canvas_ok.drift (d.mono (by karith [s.wide])), c]

theorem lift_Y {x : Z} (h : x ∈ s.set.thru s.w) :
    ∃ q, s.Lit q ∧ s.Y q = x := by
  obtain ⟨a, e, _, c, _⟩ := s.route.thru _ h
  refine ⟨s.leave s.z (x.1, a), (s.lit_leave ..).mpr ?_, ?_⟩
  · exact s.lit_canvas (lt_of_lt_of_le (by karith []) c)
  · rw [Y, hit, s.enter_leave]
    exact Prod.ext rfl e

/-! ### Working band and spool -/

abbrev radius := 0.01 * s.g.port

def slit (x : K) :=
  if s.g.tiled then cap s.radius (2*s.radius) (cfrac (x-s.z)) else 1

def spool : Spool := fun v x l => s.slit x * s.glow (v, l)

theorem radius_box : 0 < s.radius ∧ s.radius ≤ 1/1000 := by
  unfold radius
  constructor
  · karith [s.valid.port_pos]
  · karith [s.valid.port_le]

theorem radius_low : Low s.g.offset s.radius :=
  have lo : Low 0 (0.01 : K) := (Bright.milli (by karith [])).low
  (lo.mul s.valid.port_low).mono (by karith [])

private theorem capMask {r : K} (e : 0 ≤ p) (b : 0 < r ∧ r ≤ 1/1000) (l : Low p r) :
    Mask p (fun x => cap r (2*r) (cfrac x)) := by
  have w : UniformZ p (cap r (2*r)) :=
    uniform_cap (by rw [show 2*r - r = r by karith []]; exact l)
  refine ⟨uniform_comp_cfrac e w ?_, fun _ => cap_mem ..⟩
  intro x h
  have t := lt_of_cap h (by karith [b])
  exact Bright.milli (by karith [b, t])

theorem slit_ok : Mask s.g.offset s.slit := by
  unfold slit
  by_cases h : s.g.tiled = true
  · simp only [ite_eq_left h]
    refine (capMask s.valid.offset_nonneg s.radius_box s.radius_low).comp
      (UniformZ.id.sub' (UniformZ.const _)) ?_
    intro x y d
    change High _ ((y-s.z)-(x-s.z))
    rwa [sub_sub_sub_cancel_right]
  · simp only [ite_eq_right h]
    exact ⟨UniformZ.const _, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem slit_int {z'} (h : IntK (z-z')) : s.slit z = s.slit z' := by
  have g : IntK ((z-s.z) - (z'-s.z)) := by rwa [sub_sub_sub_cancel_right]
  rw [slit, slit, cfrac_int g]

theorem slit_band (h : s.slit z ≠ 0) : z ∈ s.g.band 0.45 0.55 := by
  unfold Stave.Gear.band
  split
  next e =>
    rw [slit, ite_eq_left e] at h
    have d := abs_lt.mp (lt_of_cap h (by karith [s.radius_box]))
    refine ⟨_, int_sub_cfrac (z-s.z), ?_, ?_⟩ <;>
      karith [d, s.valid.port_pos, show s.radius = 0.01 * s.g.port from rfl,
        show s.z = s.g.port/2 from rfl]
  · trivial

theorem slit_untiled (e : s.g.tiled = false) (z) : s.slit z = 1 := by
  simp [slit, e]

theorem slit_one (h : High s.g.offset (z-s.z)) : s.slit z = 1 := by
  have k : |z-s.z| < s.radius := (abs_of_pos s.radius_box.1) ▸ h.abs_lt s.radius_low
  have g := cfrac_eq' (x := z-s.z) (y := z-s.z) (by karith [k, s.radius_box])
    (by rw [sub_self]; exact IntK.zero)
  rw [slit, g, cap_eq_one (by karith [s.radius_box]) k.le, ite_self]

private theorem spool_pos {l} (h : 0.01 ≤ s.spool v z l) :
    s.slit z ≠ 0 ∧ s.glow (v, l) ≠ 0 :=
  mul_ne_zero_iff.mp (show s.spool v z l ≠ 0 by karith [h])

private theorem spool_lit {l} (h : 0.01 ≤ s.spool v z l) :
    z ∈ s.g.band 0.45 0.55 ∧ 0.92 ≤ s.shine (v, l) :=
  ⟨s.slit_band (s.spool_pos h).1, s.glow_shine (s.spool_pos h).2⟩

private theorem spool_open (h : 0.02 ≤ s.spool v z a.1) (ha : 0.06 ≤ s.canvas (v, a)) :
    z ∈ s.g.band (-1) 1 ∧ 0.05 ≤ s.shine (v, a.1) ∧ 0.05 ≤ s.canvas (v, a) := by
  have ⟨m, l⟩ := s.spool_lit (le_trans (by karith []) h)
  exact ⟨s.band_mono (by karith []) (by karith []) m, by karith [l], by karith [ha]⟩

theorem works : s.spool.Works s.r s.e s.w where
  range _ _ _ := mul_mem (s.slit_ok.mem _) (s.glow_ok.mem _)
  latched := fun _ _ _ _ j _ _ h _ => congrArg (_ * ·) (s.glow_jumps j h)
  mate h _ := congrArg (_ * ·) (s.glow_mate h)
  periodic _ _ _ _ h := congrArg (· * _) (s.slit_int h)
  untiled u _ _ _ _ := by rw [spool, spool, s.slit_untiled u, s.slit_untiled u]
  lifts :=
    (s.slit_ok.lifts.comp LiftsOn.id.snd.fst (fun _ _ => trivial)).mul
      (s.glow_ok.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ _ => trivial))
  hol v z l := by
    have e : s.g.offset ≤ s.u / 100 := by karith [s.tiny]
    have b : 1e8*s.B ≤ 1e9*s.B := by karith [s.B_pos]
    exact (((s.slit_ok.mono e).hol z).comp Hol.id.snd.fst (fun _ h => h.2.1)).mul
      (((s.glow_ok.mono b).hol (v, l)).comp (Hol.id.fst.pair Hol.id.snd.snd)
        (fun _ h => High.pair h.1 h.2.2))
  lights := s.spool_lit
  safe {v z a} h ha := s.glow_safe (q := (v, a)) (s.spool_pos h).2 ha z
  aperture h ha :=
    have ⟨u, p, c⟩ := s.spool_open h ha
    s.aperture u p c
  query q _ _ d _ _ eq h ha := by
    subst eq
    obtain ⟨u, p, c⟩ := s.spool_open h ha
    exact s.at_query q u p c d

/-! ## The spike

A periodic bump for more targeted (in tile-clock) assignments.
We prepare through the second derivative since the divergence
correction will have two levels.
-/

variable [TransferTheory] [FilterTheory]

theorem derivative_width {X X' : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X X']
    [AddCommGroup X'] [Module ℝ X'] [RepsCart X X']
    [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {g : X → A} (h : UniformZ p g) (u) :
    UniformZ p (fun x => difZ g x u) :=
  ⟨LiftsOn.difZ_family (h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial))
      (fun x _ => h.hol x) LiftsOn.id (LiftsOn.const u),
    fun x => (h.hol x).hol_difZ_const (.disc ..) u⟩

abbrev tip := s.u / 1000
abbrev tail := 4*s.g.offset

theorem tail_lt_tip : s.tail < s.tip := by unfold tail tip; karith [s.tiny]
theorem tail_pos : 0 < s.tail := by unfold tail; karith [s.tiny]
theorem tip_pos : 0 < s.tip := s.tail_pos.trans s.tail_lt_tip

def dotK (g : K → K) : K → K := fun x => difZ g x 1
abbrev avg (g : K → K) := integralZ unitZ g

structure Spike (p : ℝ) (g : K → K) : Prop extends UniformZ s.tip g where
  periodic : PeriodicZ g
  plain : s.g.tiled = false → ∀ x y, g x = g y
  price : Price p g
  narrow : s.g.tiled = true → ∀ x, g x ≠ 0 → ∃ k, IntK k ∧ High s.tail (x-k)

namespace Spike
variable {s} {g : K → K}

theorem int {x y} (h : s.Spike p g) (e : IntK (x-y)) : g x = g y :=
  (congrArg g (show x = y + (x-y) by karith [])).trans (h.periodic y _ (cartInt_k.mpr e))

private theorem dot_periodic (h : s.Spike p g) : PeriodicZ (dotK g) := by
  intro x z hz
  have sh := HolAt.id (x := x)
  have d := (h.toUniformZ.holAt _).difZ_comp (sh.add (HolAt.const z)) 1
  rw [sh.difZ_add (HolAt.const z), difZ_const, difZ_id, add_zero,
      show (fun x => g (x+z)) = g from funext fun x => h.periodic x z hz] at d
  exact d.symm

private theorem dot_zero (h : s.Spike p g) (u : s.g.tiled = false) (x) : dotK g x = 0 :=
  have e : g = fun _ => g 0 := funext fun _ => h.plain u _ _
  congrArg (dotK · x) e |>.trans (difZ_const ..)

theorem dot (h : s.Spike p g) : s.Spike (p - s.tip) (dotK g) where
  toUniformZ := derivative_width h.toUniformZ 1
  periodic := h.dot_periodic
  plain u x y := (h.dot_zero u x).trans (h.dot_zero u y).symm
  price := (h.toUniformZ.price_difZ h.price Price.one).mono (by karith [])
  narrow u x nx := by
    have e : ∃ y ∈ disc s.tail x, g y ≠ 0 := by
      by_contra! w
      exact nx ((difZ_congr (g := fun _ => 0) ⟨_, w⟩ 1).trans (difZ_const ..))
    obtain ⟨y, d, ny⟩ := e
    obtain ⟨k, i, b⟩ := h.narrow u y ny
    exact ⟨k, i, (High.sub_symm d).sub_trans b⟩

theorem avg_dot (h : s.Spike p g) : avg (dotK g) = 0 := by
  have d := integralZ_eq_sub (a := 0) (b := 1) (h.lifts.mono (Set.subset_univ _))
    (h.dot.lifts.mono (Set.subset_univ _)) (fun x _ => (h.toUniformZ.holAt x).hasDifZ _)
  rw [h.int (x := 1) (y := 0) (by rw [sub_zero]; exact IntK.one), sub_self] at d
  exact d

end Spike

abbrev knob := mon s.tip

def pulse (x : K) :=
  if s.g.tiled then cap s.knob (2*s.knob) (cfrac x) else 1

theorem knob_high : High s.tail s.knob := (Price.mon _).high s.tail_lt_tip

theorem knob_box : 0 < s.knob ∧ s.knob ≤ 1/1000 :=
  ⟨mon_pos _, (speck (s.knob_high.mono s.tail_pos.le)).2.le⟩

theorem pulse_mask : Mask s.tip s.pulse := by
  unfold pulse
  by_cases e : s.g.tiled = true
  · simp only [ite_eq_left e]
    exact capMask s.tip_pos.le s.knob_box (ExactPrice.mon _).low
  · simp only [ite_eq_right e]
    exact ⟨UniformZ.const _, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem pulse_core (x) (h : x ∈ Set.Icc 0 s.knob) : s.pulse x = 1 := by
  have a : |x| ≤ s.knob := (abs_of_nonneg h.1).trans_le h.2
  have e : cfrac x = x := cfrac_eq' (by karith [s.knob_box, a])
    (by rw [sub_self]; exact IntK.zero)
  rw [pulse, e, cap_eq_one (by karith [s.knob_box]) a, ite_self]

theorem mass_low : Low s.tip (avg s.pulse) := by
  have m : s.knob ≤ avg s.pulse := by
    have h := lower_box s.pulse_mask.lifts (fun x => (s.pulse_mask.mem x).1)
      le_rfl s.knob_box.1.le (show s.knob ≤ 1 by karith [s.knob_box])
      (fun x hx => (s.pulse_core x hx).ge)
    rw [sub_zero, mul_one] at h
    exact h
  exact (ExactPrice.mon s.tip).low.of_abs_le
    ((abs_of_pos s.knob_box.1).trans_le (m.trans (le_abs_self _)))

def beta (x : K) := (avg s.pulse)⁻¹ • s.pulse x

theorem beta_avg : avg s.beta = 1 :=
  (integralZ_smul _ _ _).trans (inv_mul_cancel₀ s.mass_low.ne_zero)

theorem beta_one (e : s.g.tiled = false) (x) : s.beta x = 1 := by
  have u : s.pulse = fun _ => 1 := funext fun _ => by simp [pulse, e]
  rw [beta, avg, u, unitZ_const, inv_one, one_smul]

theorem spike : s.Spike (-s.tip) s.beta where
  toUniformZ := (UniformZ.const _).smul s.pulse_mask.toUniformZ
  periodic x z h := by
    have q : IntK (x+z-x) := by rw [add_sub_cancel_left]; exact cartInt_k.mp h
    rw [beta, beta, pulse, pulse, cfrac_int q]
  plain e x y := by rw [s.beta_one e, s.beta_one e]
  price x := (s.mass_low.inv.smul (s.pulse_mask.price x)).mono (by karith [])
  narrow e x h := by
    have n : s.pulse x ≠ 0 := right_ne_zero_of_mul h
    rw [pulse, ite_eq_left e] at n
    have t := lt_of_cap n (by karith [s.knob_box])
    refine ⟨_, int_sub_cfrac x, ?_⟩
    rw [sub_sub_cancel]
    exact (s.knob_high.add s.knob_high).of_abs_le
      (le_trans (by karith [t]) (le_abs_self _))

abbrev sign : K := Wing.sign s.w.2

theorem sign_cases : s.sign = 1 ∨ s.sign = -1 := by
  unfold sign
  cases s.w.2
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sign_sq : s.sign * s.sign = 1 := by
  rcases s.sign_cases with h | h <;> rw [h] <;> simp

theorem sign_price : Price 0 s.sign := by
  rcases s.sign_cases with h | h
  · exact h.symm ▸ Price.one
  · exact h.symm ▸ Price.one.neg

theorem sign_int {x} (h : IntK x) : IntK (s.sign*x) := by
  rcases s.sign_cases with e | e
  · rwa [e, one_mul]
  · rw [e, neg_one_mul]
    exact h.neg

abbrev spin (q : Q) (t : K) := s.theta (launch q) + s.sign*t - s.z

private theorem oneReindex : Cart.Reindex (fun t : Clock (Fin 1) => t 0) := by
  refine ⟨?_, ?_⟩
  · change Unit ≃ Σ _ : Fin 1, Unit
    exact { toFun := fun i => ⟨0, i⟩
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := by rintro ⟨i, j⟩; fin_cases i; rfl }
  · intro t i
    rfl

theorem spin_avg {g : K → K} (l : Lifts g) (p : PeriodicZ g) (q : Q) :
    (∫ᶻ t : Clock (Fin 1), g (s.spin q (t 0)) ∂unitZ) = avg g := by
  let r := s.theta (launch q) - s.z
  have e : s.spin q = fun t => s.sign*t + r := funext fun t => by unfold spin r; karith
  have l0 : Lifts (fun t => g (s.spin q t)) := by
    rw [e]
    exact l.comp (((LiftsOn.const _).mul LiftsOn.id).add (LiftsOn.const _)) (fun _ _ => trivial)
  refine (unitZ_reindex oneReindex (l0.mono (Set.subset_univ _))).trans ?_
  rw [e]
  refine Eq.trans ?_ (unitZ_translate r p l)
  rcases s.sign_cases with h | h
  · simp only [h, one_mul]
  · simp only [h, neg_one_mul]
    have per : PeriodicZ (fun t => g (t+r)) := by
      intro t z hz
      dsimp only
      rw [add_right_comm, p _ _ hz]
    exact unitZ_neg per (l.comp (LiftsOn.id.add (LiftsOn.const r)) (fun _ _ => trivial))

theorem Spike.spin_avg {s : Station} {g : K → K} (h : s.Spike p g) (q : Q) :
    (∫ᶻ t : Clock (Fin 1), g (s.spin q (t 0)) ∂unitZ) = avg g :=
  s.spin_avg h.lifts h.periodic q

def noise := avg (fun t => (s.beta t - 1)^2)

private theorem noise_lifts : Lifts (fun t => (s.beta t - 1)^2) := by
  have k := s.spike.lifts.sub (LiftsOn.const 1)
  simp only [sq]
  exact k.mul k

theorem noise_eq (q : Q) :
    (∫ᶻ t : Clock (Fin 1), (s.beta (s.spin q (t 0)) - 1)^2 ∂unitZ) = s.noise :=
  s.spin_avg s.noise_lifts
    (fun x z h => congrArg (fun t => (t-1)^2) (s.spike.periodic x z h)) q

theorem noise_plain (e : s.g.tiled = false) : s.noise = 0 := by
  rw [noise, avg, show (fun t => (s.beta t - 1)^2) = fun _ => 0 from
    funext fun _ => by rw [s.beta_one e]; karith [], unitZ_const]

theorem noise_price : Price (-(2*s.tip)) s.noise := by
  rw [show -(2*s.tip) = 0 + (-s.tip + -s.tip) by karith []]
  refine price_integralZ_finite ?_ (s.noise_lifts.mono (Set.subset_univ _)) ?_
  · rw [unitZ_mass]
    exact Price.one
  · intro x _
    rw [sq]
    have b := (s.spike.price x).sub (Price.one.mono (by karith [s.tip_pos]))
    exact b.mul b

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

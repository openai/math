module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Latch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Sharp width in a venue

Bridge the sharp ruling primitive estimate to `Credit` geometry.
Also some tools on probe geometry: in particular, in the bright
part the central and actual positions vary on the same (sharp)
scale for pose probes. Each pose packet there contains a disc,
so probe width estimates on bright-supported functions give
ordinary holomorphic width estimates as well.

Second part: pose fields over this geometry that can also depend
on tone dials, and pushdown with full preservation of sharp width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Credit

open Ribbon ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

theorem Venue.OK.sharp {e : Venue} (h : e.OK) (w : e.Wings) :
    Sharp (e.wing w) (e.gear w.1).b (e.gear w.1).η where
  pos := show 0 < e.y.charge by yearprice []
  fee := (h.active w).valid.η_nonneg
  extent := ((h.active w).legal _ |>.wing w.2).aperture.extent
  slope := ((h.active w).legal _ |>.wing w.2).aperture.slope
  warp := ⟨_, (h.active w).valid.cost_nonneg, ((h.active w).quality.wing w.2).warp⟩
  replace := by
    have hc := (Parcel.mem_active.mp w.1.property).1
    obtain ⟨_, hr, hq⟩ := h.aura.soil ⟨.now, w.1, hc⟩ w.2
    exact ⟨_, _, hq.chart 0, hq.warp 0, fun z => (hr.rule 0 z).pos,
      fun z => (hr.rule 0 z).light⟩

end Credit
end

namespace Ribbon
open Credit ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

/-- Range of pose widths convenient for packet estimates. -/
structure Range (e : Venue) (S u : ℝ) : Prop where
  S_lo : e.y.aim e.j 1 ≤ S
  S_hi : S ≤ e.y.aim e.j 900000
  u_lo : e.y.uThin ≤ u
  u_hi : u ≤ e.y.uRich

open DSL
variable {e : Venue} (w : e.Wings) {S u : ℝ}
local notation "G" => e.gear (Subtype.val (Prod.fst w))
local notation "F" => e.wing w

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lease.Good.range {l : Lease}
    (h : l.Good e.y e.j) : Range e l.S l.u :=
  ⟨le_trans (by yearprice []) h.S_lo, le_trans h.S_hi (by yearprice []), h.u_lo, h.u_hi⟩

theorem Range.base (h : Range e S u) : 10 ^ 10 * e.y.B0 ≤ S / 2 := by
  yearprice [h.S_lo, (e.y.width_bounds (Year.aimPage e.j) 0).1]

theorem Range.big (h : Range e S u) : 10 ^ 5 * (G).b ≤ S / 2 := by
  show 10 ^ 5 * e.y.charge ≤ _
  yearprice [h.S_lo]

theorem b_pos : 0 < (G).b := show 0 < e.y.charge by yearprice []

theorem rank_eq : w.1.val.rank = e.j := (Parcel.mem_active.mp w.1.property).2

theorem before (i j) : e.y.aim e.j i < e.y.pen w.1 j :=
  e.y.page_lt (by simpa only [rank_eq w] using Year.aim_lt_pen w.1.val) _ _

theorem Range.b_le (h : Range e S u) : (G).b ≤ S / 2 := by linarith [h.big w, b_pos w]
theorem Range.half_le (h : Range e S u) : S / 2 ≤ S := by yearprice [h.S_lo]
theorem Range.u_le (h : Range e S u) : u ≤ S := by yearprice [h.S_lo, h.u_hi]
theorem Range.offset_le (h : Range e S u) : (G).offset ≤ u :=
  le_trans (show e.y.η ≤ _ by yearprice []) h.u_lo

theorem Range.add_b (h : Range e S u) : S + (G).b ≤ e.y.aim e.j 900001 := by
  show S + e.y.charge ≤ _
  exact le_trans (add_le_add_left h.S_hi _) (by yearprice [])

theorem pitch_big : e.y.aim e.j 900001 < (G).pitch - 10 * (G).b := by
  show _ < _ - 10 * e.y.charge
  yearprice [show e.y.aim e.j 900002 < (G).pitch from before w _ _]

local notation "V" => (Unit → K)
section
local notation "FF" => (fun v : V => F (v ()))

/-- Collected basic estimates for an active wing. -/
structure LoomBase : Prop where
  ok : e.OK
  rich (v) : (F v).Rich G (e.nom v)
  varies : Wing.Varies G (fun v : V => e.nom (v ())) FF
  chart : Chart.Vision (G).b (G).b (fun v => (FF v).chart)
  warp : Warp.Vision (G).b (G).cost (fun v => (FF v).chart) (fun v => (FF v).warp)

theorem loomBase [ChartTheory] [Stave.Theory] (h : e.OK) : LoomBase w :=
  let b := (b_pos w).le
  let q := (h.active w).quality
  ⟨h, fun v => (q.rich (fun _ => v)).pen w.2,
    q.varies w.2, (q.wing _).chart.chartVision b b,
    (q.wing _).warp.warpVision b (h.active w).valid.cost_nonneg⟩

variable {w}

theorem LoomBase.quality (h : LoomBase w) : Wing.Quality G FF :=
  (h.ok.active w).quality.wing w.2

def coords (p : Pos) : V × Coord K := (fun _ => p.1, p.2.2)

variable {p q : Pos} {γ : K → Pos}
variable {A A' : Type} [Reps A A'] [Arcs A]

theorem Probe.coords (hp : Probe F S u γ) (r : Range e S u) :
    Flight (S / 2) (fun t => Ribbon.coords (γ t)) :=
  Flight.pair (Flight.pi fun _ => hp.flight_v.mono r.half_le) hp.flight_a

theorem Near.coords (hp : Near F S u p q) (r : Range e S u) :
    High (S / 2) (Ribbon.coords q - Ribbon.coords p) :=
  High.pair (high_pi_iff.mpr fun _ => hp.v.mono r.half_le) hp.a

omit [Request] [Design] [Forecast] in
theorem lifts_coords : Lifts coords :=
  (.pair (.pi fun _ => .fst .id) (.snd (.snd .id)))

theorem woven_coords (r : Range e S u)
    {f : V × Coord K → A} (hf : UniformZ (G).b f) :
    Woven F S u (fun p => f (coords p)) :=
  ⟨hf.lifts.comp lifts_coords (Set.mapsTo_univ ..),
    fun _ hp => ((hp.coords r).mono (r.b_le w)).arc_comp hf⟩

theorem woven_strip (r : Range e S u)
    {f : K × V × Coord K → A} (hf : Wing.Strip G f) :
    Woven F S u (fun p => f (p.2.1, coords p)) where
  lifts := hf.lifts.comp (.pair (.fst (.snd .id)) lifts_coords) (Set.mapsTo_univ ..)
  arc _ hp :=
    let a := hp.flight_lam.mono (r.offset_le w)
    let b := (hp.coords r).mono (r.b_le w)
    hf.hol _ _ (a.arc.pair b.arc) (fun _ ht => ⟨a.mapsTo ht, b.mapsTo ht⟩)

variable (w)

/-- Canvas read in pose coordinates. -/
abbrev canvas (p : Pos) := (F p.1).canvas p.2.2

variable {w}

namespace LoomBase

variable (h : LoomBase w) (r : Range e S u)
include h r

theorem woven_center : Woven F S u (center F) :=
  (woven_coords r h.chart.embark).snd

theorem flight_center (hp : Probe F S u γ) : Flight S (fun t => center F (γ t)) :=
  ⟨(h.woven_center r).arc hp, hp.x⟩

theorem woven_actual : Woven F S u (actual F) :=
  woven_strip r h.varies.hit

theorem woven_canvas : Woven F S u (canvas w) :=
  woven_coords r h.quality.canvas

omit h r
variable [ArcTheory]

private theorem unit_high {f : V × Coord K → K}
    (hf : UniformZ (G).b f) (hb : ∀ x, f x ∈ Set.Icc 0 1)
    {x y} (m : High (G).b (x - y)) : High 0 (f x - f y) :=
  (hf.high_sub (p := 0) (price_pi_iff.mpr fun i => Price.one.of_le (hb i).1 (hb i).2) m).mono
    (by rw [zero_add, sub_self])

include h

theorem high_canvas (m : High (G).b (coords q - coords p)) :
    High 0 (canvas w q - canvas w p) :=
  unit_high (w := w) (x := coords q) (y := coords p) h.quality.canvas
    (fun x => (h.rich (x.1 ())).aperture.canvas x.2) m

theorem on (hp : On F p) (m : High (G).b (coords q - coords p)) : On F q :=
  bright_of_high
    (unit_high (w := w) (x := coords q) (y := coords p) h.quality.chart.light
      (fun x => (h.rich (x.1 ())).chart.light x.2) m) hp

include r
theorem near_on (hp : On F p) (m : Near F S u p q) : On F q :=
  h.on hp ((m.coords r).mono (r.b_le w))

variable [ChartTheory]
section
omit [ArcTheory]

/-- Small discs at bright poses are contained in pose packets. -/
theorem near (hp : On F p) (m : High (S + (G).b) (q - p)) : Near F S u p q := by
  have low : S ≤ S + (G).b := le_add_of_nonneg_right (b_pos w).le
  refine ⟨m.fst.mono low, m.snd.fst.mono (r.u_le.trans low),
    m.snd.snd.mono (r.half_le.trans low), ?_⟩
  have md : coords q ∈ disc (S + (G).b) (coords p) :=
    High.pair (high_pi_iff.mpr fun _ => m.fst) m.snd.snd
  exact (mem_disc.mp (h.chart.maps_embark ((r.b_le w).trans r.half_le)
    (v := fun _ => p.1) (a := p.2.2) (visible_iff.mpr hp) md)).snd

omit r
theorem drift (hp : On F p) : High ((G).pitch - 3 * (G).b) (actual F p - center F p) := by
  let v : V := fun _ => p.1
  have m : (v, (F p.1).enter p.2.1 p.2.2) ∈
      disc ((G).pitch - 3 * (G).b + (G).b) (v, p.2.2) := by
    rw [mem_disc, Prod.mk_sub_mk, sub_self, Wing.enter, add_sub_cancel_left]
    exact High.pair High.zero (((h.rich _).diagram.skew _ _).high (by linarith [b_pos w]))
  exact (mem_disc.mp (h.chart.maps_embark
    (by linarith [(h.rich 0).valid.lt_pitch, b_pos w])
    (v := v) (a := p.2.2) (visible_iff.mpr hp) m)).snd

end

theorem near_actual (hp : On F p) (m : Near F S u p q) :
    High S (actual F q - actual F p) := by
  have b : S ≤ (G).pitch - 3 * (G).b := by linarith [r.add_b w, pitch_big w, b_pos w]
  exact ((h.drift (h.near_on r hp m)).mono b).sub_trans
    (m.x.sub_trans ((h.drift hp).mono b).sub_symm)

theorem flight_actual (hp : Probe F S u γ) (light : On F (γ 0)) :
    Flight S (fun t => actual F (γ t)) :=
  ⟨(h.woven_actual r).arc hp, fun _ ht => h.near_actual r light (hp.near ht)⟩

omit [ArcTheory] in
/-- Uniform pose width from probe width, with bright support. -/
theorem uniform [Zero A] {f : Pos → A}
    (hf : Woven F S u f) (hs : ∀ p, f p ≠ 0 → On F p) :
    UniformZ (S + (G).b) f := by
  refine ⟨hf.lifts, fun _ γ ha hd => ?_⟩
  by_cases hh : ∃ t ∈ delta, f (γ t) ≠ 0
  · obtain ⟨s, hs', ne⟩ := hh
    exact hf.hol (γ s) ha fun _ ht => h.near r (hs _ ne)
      ((mem_disc.mp (hd ht)).sub_trans (mem_disc.mp (hd hs')).sub_symm)
  · push Not at hh
    exact (Arc.const (0 : A)).congr fun t ht => (hh t ht).symm

end LoomBase

end

/-!
# Fibres over poses

Tone-dependent fields on poses, with sharp width tested after
demodulation at the **central** position. Sharp width operations,
in particular closure under ruling differentiation *at fixed
tone dials*, using bright support. And a sharp pushdown to fields
on spacetime.
-/

local notation "T" => e.y.aim e.j 135000

/-- Dials-indexed posed field (on one wing). -/
abbrev Fiber := Dials → Pos → KC

def clocking (e : Venue) : K4 → Dials := (e.tone 0).shift

def phase (p : Pos) := clocking e (center F p)

/-- Demodulate at the center. -/
def pluck (f : Fiber) (q : Dials × Pos) : KC :=
  f (q.1 - phase w q.2) q.2

abbrev Spun (S u : ℝ) (f : Fiber) := WovenX F S u T (pluck w f)

/-- Ruling derivative. -/
def dot (f : Pos → KC) (p : Pos) : KC :=
  difZ (fun t => f (p.1, p.2.1, p.2.2.1, t)) p.2.2.2 1

variable {w}

theorem Range.dawn (r : Range e S u) : e.dawn ≤ S := by yearprice [r.S_lo]

theorem uniform_clocking (h : e.OK) : UniformZ e.dawn (clocking e) := by
  apply UniformZ.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact UniformZ.smul (.const e.scale.mask) (.apply .id 0)
  · simp only [clocking, Tuning.Scene.shift, Tuning.roll_succ]
    exact (UniformZ.smul (.const _) h.map).apply j

namespace LoomBase

theorem woven_phase (h : LoomBase w) (r : Range e S u) : Woven F S u (phase w) where
  lifts := (uniform_clocking h.ok).lifts.comp (h.woven_center r).lifts (Set.mapsTo_univ ..)
  arc _ hp := ((h.flight_center r hp).mono r.dawn).arc_comp (uniform_clocking h.ok)

theorem lifts_data (h : LoomBase w) (r : Range e S u) {f} (hf : Spun w S u f) :
    Lifts (fun q => f q.1 q.2 : Dials × Pos → KC) := by
  have k : Lifts (fun q : Dials × Pos => q.1 + phase w q.2) :=
    .add (.fst .id) ((h.woven_phase r).lifts.comp (.snd .id) (Set.mapsTo_univ ..))
  simpa only [pluck, add_sub_cancel_right] using
    hf.lifts.comp (k.pair (.snd .id)) (Set.mapsTo_univ ..)

end LoomBase

def SlowRoll (e : Venue) : Prop :=
  ∀ ⦃x y⦄, High (e.y.aim e.j 800000) (x - y) → High (e.y.aim e.j 135000) (clocking e x - clocking e y)

namespace LoomBase

variable [ChartTheory]
local notation "top" => e.y.aim e.j 900001

theorem high_phase (h : LoomBase w) (slow : SlowRoll e) (r : Range e S u)
    {p q : Pos} (hp : On F p) (m : High top (q - p)) :
    High T (phase w q - phase w p) :=
  have r' : Range e (e.y.aim e.j 900000) u :=
    ⟨by yearprice [], le_rfl, r.u_lo, r.u_hi⟩
  slow ((h.near r' hp (m.mono (r'.add_b w))).x.mono (by yearprice []))

variable [ArcTheory]

/-- Arc test robust at tiny offsets. Use f at the displaced pose
with the dials still centered according to the original pose. -/
theorem arc_data (h : LoomBase w) (slow : SlowRoll e) (r : Range e S u)
    {f} (hf : Spun w S u f) (hs : ∀ x p, f x p ≠ 0 → On F p)
    {x : K → Dials} (hx : Flight T x)
    {p q : K → Pos} (hp : Probe F S u p) (hq : Arc q)
    (m : ∀ t ∈ delta, High top (q t - p t)) :
    Arc (fun t => f (x t - phase w (p t)) (q t)) := by
  by_cases light : ∃ s ∈ delta, On F (q s)
  swap
  · refine (Arc.const 0).congr fun t ht => Eq.symm ?_
    by_contra ne
    exact light ⟨_, ht, hs _ _ ne⟩
  obtain ⟨s, hs, lit⟩ := light
  have low := r.add_b w
  have lp := h.near_on r lit (h.near r lit ((m s hs).sub_symm.mono low))
  have ls {t} (ht : t ∈ delta) := h.near_on r lp ((hp.near hs).symm.trans (hp.near ht))
  have hpq {t} (ht : t ∈ delta) := (hp.near ht).trans (h.near r (ls ht) ((m t ht).mono low))
  have hqq : Probe F S u q := probe_of_packet hq fun _ ht => hpq ht
  have b := h.woven_phase r
  have ha := hx.arc.add ((b.arc hqq).sub (b.arc hp))
  refine ((WovenX.hol hf (x 0) (p 0)) (ha.pair hq) ?_).congr ?_
  · intro t ht
    refine ⟨?_, hpq ht⟩
    rw [mem_disc, add_sub_right_comm]
    exact (hx.high ht).add (h.high_phase slow r (ls ht) (m t ht))
  · intro t _
    dsimp only [pluck]
    exact congrArg (fun X => f X (q t)) (by abel)

theorem uniform_data (h : LoomBase w) (slow : SlowRoll e) (r : Range e S u)
    {f} (hf : Spun w S u f) (hs : ∀ x p, f x p ≠ 0 → On F p) :
    UniformZ top (fun z : Dials × Pos => f z.1 z.2) := by
  refine ⟨h.lifts_data r hf, fun z γ ha hm => ?_⟩
  have hx : Flight T (fun t => (γ t).1) :=
    ⟨ha.fst, fun _ ht =>
      ((mem_disc.mp (hm ht)).sub_trans (mem_disc.mp (hm zero_mem_delta)).sub_symm).fst.mono
        (by yearprice [])⟩
  have hp : Probe F S u (fun _ => z.2) :=
    probe_of_packet (.const _) fun _ _ => Near.refl _
  simpa only [add_sub_cancel_right] using h.arc_data slow r hf hs
    (hx.add (.const (phase w z.2))) hp ha.snd (fun _ ht => (mem_disc.mp (hm ht)).snd)

variable [TransferTheory] [FilterTheory]

/-- Ruling derivative at fixed dials retains sharp demodulated
width. Use ordinary width for liftability and existence. For
sharp arc tests on the derivative use the robustness lemma to
vary ruling time by an independent increment. -/
theorem spun_dot (h : LoomBase w) (slow : SlowRoll e) (r : Range e S u)
    {f} (hf : Spun w S u f) (hs : ∀ x p, f x p ≠ 0 → On F p) :
    Spun w S u (fun x => dot (f x)) := by
  let g (z : Dials × Pos) := f z.1 z.2
  have hg : UniformZ top g := h.uniform_data slow r hf hs
  let d : Pos := (0, 0, 0, 1)
  let k (z : Dials × Pos) := (z.1 - phase w z.2, z.2)
  have eq : pluck w (fun x => dot (f x)) = fun z => difZ g (k z) (0, d) := by
    funext z
    unfold pluck dot
    refine difZ_congr_line (Filter.Eventually.of_forall fun _ => ?_)
    rcases z with ⟨_, _, _, _, _⟩
    simp [g, k, d]
  unfold Spun
  rw [eq]
  constructor
  · have hk : Lifts k := .pair
      (.sub (.fst .id) ((h.woven_phase r).lifts.comp (.snd .id) (Set.mapsTo_univ ..)))
      (.snd .id)
    exact (hg.difZ_dir _).lifts.comp hk (Set.mapsTo_univ ..)
  intro γ hp
  refine arc_of_hasDifZ (fun t _ => (hg.holAt (k (γ t))).hasDifZ _) ?_
  filter_upwards [disc_mem_nhdsZ top] with a ha
  have m : High top a := sub_zero a ▸ mem_disc.mp ha
  have ma : High top (a • d) := by
    simpa using m.smul_price (show Price 0 d from .pair .zero (.pair .zero (.pair .zero .one)))
  simp only [g, k, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  refine h.arc_data slow r hf hs ⟨hp.arc.fst, hp.shift⟩ hp.probe
    (hp.arc.snd.add (.const _)) (fun _ _ => ?_)
  simpa using ma

end LoomBase

/-! ## Pushdown -/

local notation "C" => (fun v => Wing.chart (F v))

variable (w)

/-- Turn posed fields into signals in *central* coordinates. -/
def dye (f : Fiber) : Signal :=
  fun v x zx => (C v).push 0 (fun a => f x (v, zx.1, a)) zx.2

def Dressed (f : Fiber) : Prop :=
  ∀ ⦃v a z x⦄, Stave.Bright ((C v).light a) →
    dye w f v x (z, (C v).pos a) = f x (v, z, a)

section
variable {w} [ChartTheory]

omit [Request] [Design] [Forecast] in
private theorem visible_share {c : Chart K} (h : c.Legal) {x} (hx : 0 < c.pad x) :
    ∃ j, Visible (c.share j x) := by
  have hp : (0 : ℝ) < Fintype.card Branch := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hh
  have i (j) : c.share j x < K.real ((Fintype.card Branch : ℝ)⁻¹) :=
    not_le.mp fun hj => hh j (visible_iff.mpr ⟨_, inv_pos.mpr hp, hj⟩)
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => i j)
  rw [h.sum_share hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← map_natCast K.real, ← map_mul, mul_inv_cancel₀ hp.ne', map_one] at this
  exact lt_irrefl _ this

omit [ChartTheory] in
theorem dye_visible {f : Fiber} {v z x y} (ne : dye w f v x (z, y) ≠ 0) :
    Visible ((C v).pad y) :=
  ⟨0, left_ne_zero_of_mul (show _ * _ ≠ 0 from ne)⟩

namespace LoomBase

variable (h : LoomBase w)
include h

theorem pose_of_dye {f : Fiber} {v z x y} (ne : dye w f v x (z, y) ≠ 0) :
    ∃ a, (C v).pos a = y ∧ Stave.Bright ((C v).light a) := by
  have k := (h.rich v).chart
  have hp := dye_visible ne
  obtain ⟨j, hj⟩ := visible_share k hp.pos
  exact ⟨_, k.pos_back hp.pos hj.pos, k.light_back hp.pos hj.pos ▸ visible_iff.mp hp⟩

theorem dressed {f : Fiber}
    (light : ∀ x p, f x p ≠ 0 → (C p.1).light p.2.2 = 1)
    (mate : ∀ x z v a b, (F v).Mate a b → f x (v, z, a) = f x (v, z, b)) :
    Dressed w f := by
  intro v a z x hb
  let k := (h.rich v).chart
  let y := (C v).pos a
  have ha := (visible_iff.mpr hb).pos
  have eq := k.pad_at ha
  have hy : 0 < (C v).pad y := eq.symm ▸ ha
  have his (j) :
      ((C v).share j y : KC) * f x (v, z, (C v).back j y) =
      ((C v).share j y : KC) * f x (v, z, a) := by
    rcases (k.share j y).1.eq_or_lt with hh|hh
    · rw [← hh, KC.ofK_zero, zero_mul, zero_mul]
    · have he := (k.light_back hy hh).trans eq
      have bb : Stave.Bright ((C v).light ((C v).back j y)) := he.symm ▸ hb
      rw [mate x z v _ a ⟨bb, hb, he.symm ▸ ha, ha, k.pos_back hy hh⟩]
  unfold dye Chart.push
  rw [Finset.sum_congr rfl (fun j _ => his j), ← Finset.sum_mul, ← KC.ofK_sum,
    k.sum_share hy, KC.ofK_one, one_mul, eq]
  by_cases hn : f x (v, z, a) = 0
  · rw [hn, mul_zero]
  have he : (C v).light a = 1 := light _ _ hn
  rw [he, flare_one (by simp), one_mul]

theorem lifts_dye (r : Range e S u)
    {f} (hf : Spun w S u f) :
    Lifts (demod e.tone (dye w f)) := by
  let b : Site → V × K4 := fun g => (fun _ => g.1, g.2.2.2)
  have hb : Lifts b := .pair (.pi fun _ => .fst .id) (.snd (.snd (.snd .id)))
  have lev : Lifts (fun g : Site => g.2.1 - clocking e g.2.2.2) :=
    .sub (.fst (.snd .id)) ((uniform_clocking h.ok).lifts.comp hb.snd (Set.mapsTo_univ ..))
  unfold demod dye Chart.push
  refine .mul ((flare_uniform _).lifts.comp
    (h.quality.chart.pad.lifts.comp hb (Set.mapsTo_univ ..)) (Set.mapsTo_univ ..))
    (.sum fun j _ => ?_)
  exact .mul ((h.quality.chart.share j).lifts.comp hb (Set.mapsTo_univ ..)).ofK
    ((h.lifts_data r hf).comp
      (lev.pair (.pair (.fst .id) (.pair (.fst (.snd (.snd .id)))
        (((h.chart.land j).lifts.comp hb (Set.mapsTo_univ ..)).snd))))
      (Set.mapsTo_univ ..))

variable [ArcTheory]

omit h in
private theorem mark {g : V × K4 → K} {b : K → V × K4}
    (hb : Flight (G).b b) (hg : UniformZ (G).b g)
    (hp : ∀ x, g x ∈ Set.Icc 0 1) {s} (hs : s ∈ delta) (hs' : Visible (g (b s))) :
    ∀ t ∈ delta, Visible (g (b t)) := by
  have price : Price 0 g :=
    price_pi_iff.mpr fun i => Price.one.of_le (hp i).1 (hp i).2
  have hi := (hb.comp_price le_rfl hg price).mono (show 0 ≤ _ by simp)
  exact fun _ ht => visible_iff.mpr (hi.bright ht hs (visible_iff.mp hs'))

/-- Observation at the center lifts back to a pose probe.
Choose a chart branch of visible share, persisting on the whole arc.
This is how pushdown keeps the full width. -/
private theorem look_probe {l : Lease} (r : Range e l.S l.u)
    {g : K → Site} (hg : Look e.y e.j l g)
    {s} (hs : s ∈ delta) (hp : Visible ((C (g s).1).pad (g s).2.2.2)) :
    ∃ p : K → Pos,
      ProbeX F l.S l.u T (fun t => ((g t).2.1, p t)) ∧
      (∀ t ∈ delta,
        (p t).1 = (g t).1 ∧ (p t).2.1 = (g t).2.2.1 ∧
        center F (p t) = (g t).2.2.2 ∧ On F (p t)) := by
  let b : K → V × K4 := fun t => (fun _ => (g t).1, (g t).2.2.2)
  have hb : Flight l.S b :=
    .pair (.pi fun _ => ⟨hg.arc.fst, hg.v⟩) ⟨hg.arc.snd.snd.snd, hg.x⟩
  obtain ⟨j, hj⟩ := visible_share (h.rich _).chart hp.pos
  have hb' := hb.mono ((r.b_le w).trans r.half_le)
  have P := mark (w := w) hb' h.quality.chart.pad
    (fun _ => (h.rich _).chart.pad _) hs hp
  have J := mark (w := w) hb' (h.quality.chart.share j)
    (fun _ => (h.rich _).chart.share _ _) hs hj
  let a t := (C (g t).1).back j (g t).2.2.2
  have fa : Flight (l.S / 2) a := by
    refine ⟨(hb'.arc_comp (h.chart.land j)).snd, fun t ht => ?_⟩
    exact (mem_disc.mp (h.chart.maps_land (r.b_le w)
      (P 0 zero_mem_delta) (J 0 zero_mem_delta)
      ((hb.high ht).mono (by linarith [r.b_le w])))).snd
  let p : K → Pos := fun t => ((g t).1, (g t).2.2.1, a t)
  have ap : Arc p := hg.arc.fst.pair (hg.arc.snd.snd.fst.pair fa.arc)
  have eq t (ht : t ∈ delta) : center F (p t) = (g t).2.2.2 :=
    (h.rich _).chart.pos_back (P _ ht).pos (J _ ht).pos
  refine ⟨p, ⟨hg.arc.snd.fst.pair ap, hg.X, ap, hg.v, hg.z, fa.high, fun t ht => ?_⟩,
    fun t ht => ⟨rfl, rfl, eq t ht, ?_⟩⟩
  · rw [eq t ht, eq _ zero_mem_delta]
    exact hg.x ht
  · change Stave.Bright ((C (g t).1).light ((C _).back j _))
    rw [(h.rich _).chart.light_back (P _ ht).pos (J _ ht).pos]
    exact visible_iff.mp (P _ ht)

theorem arc_dye {l : Lease} (r : Range e l.S l.u)
    {f} (hf : Spun w l.S l.u f) (hd : Dressed w f)
    {g : K → Site} (hg : Look e.y e.j l g) :
    Arc (demod e.tone (dye w f) ∘ g) := by
  by_cases vis : ∃ s ∈ delta, Visible ((C (g s).1).pad (g s).2.2.2)
  · obtain ⟨s, hs, hp⟩ := vis
    obtain ⟨p, q, eq⟩ := h.look_probe r hg hs hp
    refine (hf.arc q).congr fun t ht => ?_
    obtain ⟨i, j, k, l⟩ := eq t ht
    dsimp only [Function.comp_apply, demod]
    rw [← k, ← i, ← j]
    exact (hd l).symm
  · exact (Arc.const (0 : KC)).congr fun t ht => (not_ne_iff.mp fun n =>
      vis ⟨_, ht, dye_visible n⟩).symm

end LoomBase

end

/-! ## Covariance -/

/-- Steps generating the covariance we require of posed scalars.
Combines offset periodicity (higher symmetry for untiled pens)
and the latching condition for jumps. -/
inductive Twin : Pos → Pos → Prop where
  | offset {v a r r'} : (IntK (r' - r) ∨ (G).tiled = false) →
      Twin (v, r, a) (v, r', a)
  | latch {v v' t z a b r} : e.group.Jump v v' t z →
      Pass.Latch (F v) (F v') (.az t z) a b →
      Twin (v, r, a) (v', r, b)

def Twinly {A : Type} (f : Pos → A) : Prop :=
  ∀ ⦃p q⦄, Twin w p q → f q = f p

def Latches : Prop :=
  ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → Pass.LatchLaw G (F v) (F v') (.az t z)

abbrev Blinks (p : Pos) := Rotate.Flash (F p.1) p.2.2

variable {w}

theorem Twin.symm {p q} (t : Twin w p q) : Twin w q p := by
  cases t with
  | offset h => exact .offset (h.imp_left fun h => by simpa using h.neg)
  | latch j l => exact .latch j.symm (Rotate.Iso.symm_az .. ▸ l.symm)

/-- If supported on flashes, latches force equality along the ruling. -/
theorem Twinly.along {A : Type} [Zero A] {f : Pos → A}
    (hf : Twinly w f) (m : Latches w) (hs : ∀ p, f p ≠ 0 → Blinks w p)
    {p q} (t : Twin w p q) (s) :
    f (q.1, q.2.1, q.2.2.1, s) = f (p.1, p.2.1, p.2.2.1, s) := by
  cases t with
  | offset h => exact hf (.offset h)
  | @latch v v' _ _ a b r j l =>
    by_cases a0 : f (v, r, a.1, s) = 0
    · by_cases b0 : f (v', r, b.1, s) = 0
      · exact b0.trans a0.symm
      · exact hf (.latch j ((m j).along l (.inr (hs _ b0))))
    · exact hf (.latch j ((m j).along l (.inl (hs _ a0))))

theorem Twin.ruling {p q} (t : Twin w p q) (m : Latches w) : q.2.2.2 = p.2.2.2 := by
  cases t with
  | offset => rfl
  | latch j l => exact ((m j).patch l).ruling

theorem Twinly.dot {f : Pos → KC} (hf : Twinly w f)
    (m : Latches w) (hs : ∀ p, f p ≠ 0 → Blinks w p) : Twinly w (Ribbon.dot f) := by
  intro p q t
  rw [Ribbon.dot, Ribbon.dot, funext (hf.along m hs t), t.ruling m]

variable [ChartTheory]

theorem LoomBase.dressed_of_twin (h : LoomBase w)
    {f : Fiber} (hf : ∀ x, Twinly w (f x)) (hs : ∀ x p, f x p ≠ 0 → Blinks w p) :
    Dressed w f := by
  apply h.dressed
  · intro x p n
    exact (h.rich _).aperture.light (lt_of_lt_of_le (by norm_num) (hs x p n).canvas)
  · intro x z v a b m
    by_cases ha : Rotate.Flash (F v) a
    · exact (hf x (.latch .refl ((Pass.latch_zero_iff (h.rich _).toLegal).mpr ⟨ha, m⟩))).symm
    · have hb := (Pass.mate_flash_iff (h.rich _).toLegal m).not.mp ha
      rw [not_ne_iff.mp fun n => ha (hs x (v, z, a) n), not_ne_iff.mp fun n => hb (hs x (v, z, b) n)]

theorem LoomBase.turns (h : LoomBase w)
    {f : Fiber} (hf : ∀ x, Twinly w (f x)) (hs : ∀ x p, f x p ≠ 0 → Blinks w p)
    (m : Latches w) :
    Signal.Turns e.group (dye w f) := by
  have d := h.dressed_of_twin hf hs
  have one {v v' t z} (j : e.group.Jump v v' t z) {x r y}
      (ne : dye w f v x (r, y) ≠ 0) :
      dye w f v' x (r, (Rotate.Iso.az t z).pos y) = dye w f v x (r, y) := by
    obtain ⟨a, rfl, hb⟩ := h.pose_of_dye ne
    rw [d hb] at ne ⊢
    obtain ⟨b, l⟩ := (m j).left (hs x _ ne)
    rw [← l.pos, d (Pass.lit_of_flash (h.rich _).aperture l.right)]
    exact hf x (.latch j l)
  intro v v' t z j x r y
  by_cases n : dye w f v x (r, y) ≠ 0
  · exact one j n
  by_cases n' : dye w f v' x (r, (Rotate.Iso.az t z).pos y) ≠ 0
  · simpa only [← Rotate.Iso.symm_az, Rotate.Iso.pos_symm_pos] using (one j.symm n').symm
  exact (not_ne_iff.mp n').trans (not_ne_iff.mp n).symm

def Chorus (w : e.Wings) (l : Lease) (k : Rate e.y) (f : Fiber) (p : Pos) : Prop :=
  Tuning.Song (e.tone p.1) e.badge (l.keys e.y) (l.air p.1) k (center (e.wing w) p)
    (fun x => pluck w f (x, p))

omit [ChartTheory] in
theorem dye_congr {f g : Fiber} {v x x' z z' y}
    (h : ∀ a, f x (v, z, a) = g x' (v, z', a)) :
    dye w f v x (z, y) = dye w g v x' (z', y) := by
  dsimp only [dye]
  rw [funext h]

theorem LoomBase.sticker [ArcTheory] (h : LoomBase w)
    {l : Lease} (r : Range e l.S l.u) {k f}
    (sh : Spun w l.S l.u f) (hf : ∀ x, Twinly w (f x))
    (hs : ∀ x p, f x p ≠ 0 → Blinks w p)
    (hd : ∀ p, PeriodicZ (fun x => f x p))
    (hc : ∀ p, Chorus w l k f p)
    {a} (hp : Price a f) :
    Sticker e.desk l (G).tiled k a (dye w f) := by
  have d := h.dressed_of_twin hf hs
  refine ⟨?_, ?_, ?_, ?_, h.lifts_dye r sh, fun _ => h.arc_dye r sh d, ?_⟩
  · rintro v x ⟨z, y⟩
    by_cases n : dye w f v x (z, y) = 0
    · exact n.symm ▸ Price.zero
    obtain ⟨b, rfl, hb⟩ := h.pose_of_dye n
    rw [d hb]
    exact hp x _
  · exact fun _ _ _ _ hs => dye_congr fun _ => hd _ _ _ hs
  · intro v x y z i hi
    exact dye_congr fun _ => hf x (.offset (.inl (by simpa using cartInt_k.mp hi)))
  · exact fun ht _ x _ _ => dye_congr fun _ => hf x (.offset (.inr ht))
  · intro v z y
    dsimp only [demod]
    by_cases hh : ∃ x, dye w f v x (z, y) ≠ 0
    · obtain ⟨_, n⟩ := hh
      obtain ⟨b, rfl, hb⟩ := h.pose_of_dye n
      simp_rw [d hb]
      exact hc (v, z, b)
    · push Not at hh
      simp_rw [hh]
      exact Tuning.Song.zero

omit [ChartTheory]

open scoped ComplexConjugate

theorem conj_dye (w : e.Wings) (f : Fiber) (v x zx) :
    conj (dye w f v x zx) = dye w (fun X p => conj (f X p)) v x zx := by
  simp only [dye, Chart.push, flare, map_mul, map_sum, KC.conj_ofK]

theorem dye_zero (w : e.Wings) : dye w 0 = 0 := by
  funext v x zx
  simp [dye, Chart.push]

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

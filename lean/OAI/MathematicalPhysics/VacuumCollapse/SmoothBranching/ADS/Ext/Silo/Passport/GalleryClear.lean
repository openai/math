module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.EastWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsJump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsForeshore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Concert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Attached
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Making room for the transition packet

Geometry license on the slow side of a transition. From this year's
vantage, the transition geometry is very small and paid out of
this year's budget. Each guest chord can be handled by the short-chord
criteria. For anisotropic calls we include a clearance test on the area
of the guest; we can then call on the crossings of the year with the
guest on exactly the same footing as with inner ordinary chords.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc D.G D.G.Head D.Geo DSL T.Glide

variable [Zoom]

/-! ## Utility lemmas -/

theorem lamp_pad {w : Wing K} (h : w.chart.Legal)
    {x} (hp : 0 < w.chart.pad x) : Lamp w x := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < w.chart.share j x := by
    by_contra! H
    exact one_pos.not_ge ((h.sum_share hp).symm.trans_le (Finset.sum_nonpos (fun j _ => H j)))
  exact ⟨_, (h.light_back hp hj).symm ▸ hp, h.pos_back hp hj⟩

variable {ρ : Type} {t : Toll}

theorem chart_cost {w η η' : ℝ} {x : (ρ → K) → Chart K}
    (h : Chart.Quality w η x) (hc : η ≤ η') : Chart.Quality w η' x :=
  { h with
    dif_pos hl _ hp := (h.dif_pos hl hp).mono (neg_le_neg hc)
    dif_back hl hs _ hp := (h.dif_back hl hs hp).mono (neg_le_neg hc) }

/-- Conditioning token when the given chart itself has the cheap conditioning. -/
theorem token {r : (ρ → K) → Ruling}
    (h : Tabs.Standard t.charge r)
    (he : Chart.Quality t.charge t.η (fun v => (r v).chart)) (hp : 0 ≤ t.η) :
    Token t r :=
  ⟨_, .refl _, le_rfl, h.nonneg, hp, h.nonneg, fun _ => he, fun _ => h.warp⟩

variable [Request] [Design] [Forecast]

/-- Guest overhead for anisotropic widths. -/
abbrev airGap (i : Issue) : ℝ := i.y.x / i.menu.v 244.85

/-- Clearance needed for extra weather meeting the guest. -/
def ClearG (i : Issue) (P : Tabs.Weather ρ) (t : Toll) (σ : ℝ) : Prop :=
  ∀ q ∈ P \ broad t, (∃ k ∈ q.scale.dom, (q.visit k).2 ∈ i.area) →
    let ℓ := D.Depth.D0 i.y.x
    ∃ a, q = Tabs.ray a ∧
      Echo.Sees i.ann ℓ (2*ℓ) (airGap i) (t.wide+2*σ) (fun t => (a t).2)

namespace LongBand
open scoped KArith
variable {i : Issue} {σ : ℝ}

abbrev photo (i : Issue) := i.concert.picture 0

abbrev depth (i : Issue) := D.Depth.D0 i.y.x

/-! ## ThroughDepth -/

variable (i)

theorem W_price : ExactPrice (2 * depth i) i.d.W := .mon _

theorem W_pos : 0 < i.d.W := mon_pos _

theorem W_tiny {a : K} (ha : Price 0 a) : a * i.d.W < i.y.dial.a := by
  refine tiny (scalePrice (W_price i) ha) (ExactPrice.mon i.y.dialPrices.a).low ?_ (mon_pos _)
  rw [i.y.prices_a]
  eprice [i.y.pos]

variable {i}

theorem width {x} (hx : x ∈ i.area) : |i.h.level x| ≤ 5 * i.d.W := by
  simpa only [map_one, show (4 + 1 : K) = 5 by norm_num] using hx.2 1 one_pos

theorem zone_sub (b : Ticket) (h : b.slip.Sequence) :
    b.filmIssue.area ⊆ zone b.vintage := by
  intro x hx
  have he := b.slip.H_pos
  refine le_trans (width hx) ?_
  refine le_trans ?_ (le_mul_of_one_le_left he.le (by norm_num))
  refine (tiny (scalePrice (W_price b.filmIssue) (Price.ofNat 5)) b.slip.H_price.low ?_ he).le
  apply lt_trans (W_lt_x h)
  change b.slip.x < 2 * D.Depth.D0 b.slip.x
  eprice [b.slip.pos]

/-! ## Pocket scales -/

theorem fee (i : Issue) : (photo i).fee = depth i := i.concert.fee_zero

theorem diam (i : Issue) : (photo i).diam = i.d.W := i.concert.diam_zero

private theorem gap (i : Issue) :
    ExactPrice (2 * depth i) ((photo i).taper.hi - (photo i).taper.lo) := by
  have p : ExactPrice 0 (10 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (by norm_num : (10 : ℝ) ≠ 0)
  change ExactPrice _ (-0.1 * (photo i).diam - -0.2 * (photo i).diam)
  rw [diam i, show ∀ x : K, -0.1*x - -0.2*x = x/10 by intro; ring]
  simpa only [sub_zero] using (W_price i).div p

theorem pays (i : Issue) : 100 * (2 * depth i) ≤ i.y.x * c 69 := by
  eprice [i.y.pos]

theorem limit {u} (ht : t.Valid i.y.year u) (hs : σ ≤ t.η) :
    10 * (t.wide + 2 * σ) ≤ airGap i := by
  unfold Toll.wide
  calc
    _ ≤ 10 * (t.η * c 60 + 2 * t.η) := by
      gcongr
      exact ht.fee_max
    _ ≤ _ := by rw [ht.η]; eprice [i.y.pos]

variable [Camera] {a : (photo i).Album}

/-- The transition chords as short chords. -/
def skein (a : (photo i).Album) (j : Seat) : Skein :=
  ⟨a.coil j, 2 * depth i, airGap i⟩

theorem spun (ha : a.Valid) (j : Seat) : (skein a j).Spun where
  toTuned := ha.tuned j
  ζ_lo := by
    change 1e8 * (i.y.f * D.Dial.buffer i.menu) ≤ airGap i
    eprice [i.y.pos]
  ζ_hi := by
    change airGap i ≤ i.y.f * pitchFee i.menu
    eprice [i.y.pos]
  cut_ge := by
    change 2 * (photo i).fee ≤ 2 * depth i
    rw [fee]
  gap := gap i
  narrow h := False.elim (by
    change 2 * (photo i).fee < 2 * depth i at h
    rw [fee] at h
    exact lt_irrefl _ h)

/-- Every lamp lies in the area set aside (not only the shutter). -/
theorem lamp (ha : a.Valid) (j : Seat) {x} (hx : Lamp (a.coil j).wing x) : x ∈ i.area := by
  refine ⟨((ha.look j).admit hx).mono (mon_pos _).le (by norm_num),
    fun e he => ?_⟩
  obtain ⟨lo, hi⟩ := (ha.look j).range hx
  rw [diam] at lo hi
  apply le_trans (b := 4 * i.d.W)
  · change -0.2 * i.d.W ≤ i.h.level x at lo
    change i.h.level x ≤ 2.01 * i.d.W at hi
    exact abs_le.mpr ⟨by karith [lo,W_pos i], by karith [hi,W_pos i]⟩
  apply mul_le_mul_of_nonneg_right _ (W_pos i).le
  apply le_add_of_nonneg_right
  simpa only [map_zero] using K.real_strictMono.monotone he.le

/-! ## Budgeting -/

theorem pad (ha : a.Valid) (j : Seat) {x}
    (hx : Stave.Bright ((a.coil j).wing.chart.pad x)) : x ∈ i.area :=
  lamp ha j (lamp_pad (ha.tuned j).chart_legal (bright_pos hx))

private theorem clear {w : ℝ} (hw : i.y.x * c 69 ≤ w) (j : Seat) :
    (a.coil j).Clear w := by
  have e : 2 * depth i ≤ w - (a.coil j).slack := by
    apply le_sub_iff_add_le.mpr
    apply le_trans _ hw
    change 2 * depth i + 1e8 * (i.y.f * D.Dial.buffer i.menu) ≤ _
    eprice [i.y.pos]
  refine ⟨?_, (gap i).low.mono e⟩
  change 2 * (photo i).fee ≤ _
  rwa [fee]

theorem standard [Finite ρ] {u} (ha : a.Valid) (ht : t.Valid i.y.year u)
    (hw : i.y.x * c 69 ≤ t.charge) (j : Seat) :
    let f := fun _ : ρ → K => Tabs.ruling (a.coil j).wing
    Palette.Quality t.charge t.charge t.fee (Tabs.palette f 0) ∧
    Tabs.Standard t.charge f ∧ Token t f := by
  intro f
  have core (cost : ℝ) (hc : 0 ≤ cost) :=
    (ha.tuned j).quality (r := {(photo i).gear with b := t.charge, cost := cost})
      {(ha.fits j) with fee := clear hw j, warp := hc} ρ
  have quality := core t.fee ht.fee_nonneg
  have standard : Tabs.Standard t.charge f :=
    ⟨ht.charge_pos.le, quality.chart, (core t.charge ht.charge_pos.le).warp⟩
  refine ⟨⟨le_rfl, ht.charge_pos.le, ht.charge_pos.le, ht.fee_nonneg,
    fun _ => quality.chart, fun _ => quality.warp⟩,
    standard, token standard ?_ ht.η_pos.le⟩
  refine chart_cost ((ha.tuned j).chart (clear hw j) ρ) ?_
  change 1000 * i.cost ≤ _
  rw [ht.η]
  eprice [i.y.pos]

variable [Finite ρ] {P : Tabs.Weather ρ} {u : ℝ}

/-- Probe budget and guest crossing with both halves, now using clearance.
The short chords in the current year can have arbitrary pitches; separation
in length price suffices. -/
theorem license [D.Geo.Pair] {p : Portfolio ρ} {s Z cs}
    (ha : a.Valid) (hP : Tabs.Weather.Valid P) (ht : t.Valid i.y.year u)
    (hw : i.y.x * c 69 ≤ t.charge) (hs : σ ∈ Set.Icc 0 t.η)
    (hclear : ClearG i P t σ)
    (hin : Inner P t p s i.ann Z σ cs)
    (hout : Outer P t p s i.ann Z σ)
    (hh : ∀ v x, Healthy (p.base v x))
    (hz : i.area ⊆ Z)
    (hd : ∀ a ∈ inner s, ∀ e, (cs a e).fee ≠ depth i)
    (j : Seat) :
    let f := fun _ : ρ → K => Tabs.ruling (a.coil j).wing
    Admitted P t f ∧ p.Beats P t s f := by
  obtain ⟨quality,std,tok⟩ := standard (ρ := ρ) ha ht hw j
  have bill : (skein a j).Funded (fun _ => (a.coil j).wing) P t.wide σ t.charge := {
    spun := spun ha j
    holds _ := (skein a j).holds
    valid := hP
    width := ht.wide_nonneg
    yaw := hs.1
    limit := limit ht hs.2
    pays := (pays i).trans hw
    standard := std
    healthy v x hx := hin.quiet v (hz (pad ha j hx)) ▸ hh v x
    fair := by
      rintro q hq ⟨k,hk,hb⟩
      obtain ⟨r,e,hr⟩ := hclear q hq ⟨k,hk,pad ha j hb⟩
      refine ⟨r,e,?_⟩
      change Echo.Sees i.ann (photo i).fee (2 * depth i) (airGap i) _ _
      rw [fee]
      exact hr
  }
  refine ⟨⟨quality, bill.ready, tok⟩, hin.beats hout bill rfl
    (fun _ _ hx => hz (pad ha j hx)) (fun a hx e =>
      ⟨hin.ann hx e, fun eq => (hd a hx e (eq.trans (fee i))).elim⟩)⟩

end LongBand

open LongBand

variable [Pen.Press] [Camera] [Flute] [Heads]
variable {i : Issue}

theorem roll_east (hi : i.Credible) (a : (photo i).Album) (j : Seat) :
    i.roll.wing (i.east j) = (a.coil j).wing :=
  congrArg _ (hi.receipt.spindle (i.east j))

variable [CameraLaw] [D.E.Size] [Maker] [Office] [Company]

theorem ClearG.guest [Finite ρ] [D.Geo.Pair]
    {P : Tabs.Weather ρ} {p : Portfolio ρ} {s Z σ cs u}
    (h : ClearG i P t σ)
    (hi : i.Credible)
    (hP : Tabs.Weather.Valid P) (ht : t.Valid i.y.year u)
    (hw : i.y.x * c 69 ≤ t.charge) (hs : σ ∈ Set.Icc 0 t.η)
    (hin : Inner P t p s i.ann Z σ cs)
    (hout : Outer P t p s i.ann Z σ)
    (hh : ∀ v x, Healthy (p.base v x))
    (hz : i.area ⊆ Z)
    (hd : ∀ a ∈ inner s, ∀ e, (cs a e).fee ≠ D.Depth.D0 i.y.x) :
    Welcome P t i p s := by
  obtain ⟨a,ha⟩ := CameraLaw.album (photo i) (hi.ready.picture 0)
  have ok (j : Seat) :
      Admitted P t (fun _ => Office.geo i j) ∧ p.Beats P t s (fun _ => Office.geo i j) := by
    rw [Company.geo, Issue.chord, roll_east hi a]
    exact license ha hP ht hw hs h hin hout hh hz hd j
  exact ⟨fun j => (ok j).1, fun j => (ok j).2⟩

end

section
open ZoomCalc D.G D.G.Head D.Geo DSL Rotate T.Glide

variable [Request] [Design] [Forecast] [Zoom]

theorem broad_clearG {ρ : Type} (i : Issue) (t : Toll) (σ : ℝ) :
    ClearG i (broad (ρ := ρ) t) t σ :=
  fun _ h => (h.2 h.1).elim

/-! ## Admission from two shells

We specialize to the layout underlying the guest's own year. Thus
it's enough to check ordinary inner and outer shells, clearance for G,
and the year tariff. Separation is automatic.
-/

variable [Pen.Press] [Camera] [Flute] [Heads]
variable [D.E.Size] [Maker] [Office] [Company]
variable [Widget] [D.Geo.Pair]

theorem ClearG.welcome [CameraLaw] {b : Ticket} {ρ : Type} [Finite ρ] {P t σ u}
    {p : Portfolio ρ} {s l crop}
    (h : ClearG b.filmIssue P t σ)
    (hi : b.filmIssue.Credible)
    (hP : Tabs.Weather.Valid P)
    (ht : t.Valid b.slip.year u)
    (hw : b.slip.x * c 69 ≤ t.charge)
    (hs : σ ∈ Set.Icc 0 t.η)
    (hin : Inner P t p s b.hall.ann (zone b.vintage) σ
      ((l : Wiring b.vintage).skein crop))
    (hout : Outer P t p s b.hall.ann (zone b.vintage) σ)
    (hh : ∀ v x, Healthy (p.base v x)) :
    Welcome P t b.filmIssue p s := by
  refine h.guest hi hP ht hw hs hin hout hh (LongBand.zone_sub b l.fresh.seq) ?_
  intro a _ _
  have seq : b.slip.Sequence := l.fresh.seq
  change (row a).fee b.slip ≠ D.Depth.D0 b.slip.x
  exact ((seq.fee_bounds (row a)).2.trans_lt (by eprice [b.slip.pos])).ne

variable [Block] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable {P : Tabs.Weather (Fin 3)} {t : Toll} {σ : ℝ}

theorem License.welcome [CameraLaw] {b : Brochure} {q u}
    (h : License b q P t σ)
    (hi : b.filmIssue.Credible)
    (ht : t.Valid b.slip.year u)
    (hw : b.slip.x * c 69 ≤ t.charge)
    (hg : ClearG b.filmIssue P t σ) :
    Welcome P t b.filmIssue (folio b q) (all b q) := by
  obtain ⟨l,r⟩ := h.inside
  exact hg.welcome hi h.weather ht hw h.yaw r h.outside h.healthy

end

/-! ## Crossing the previous transition

A license of a cropped year works not only as a geometry in
its own right. We can present it to the previous transition as
acceptable chords. Indeed the dials are chosen so the cropped
short chords harmonize: pitch and price of length are the ones
the transition is expecting.

For this we need also that outer chords are based away from the
transition area.
-/

section
open ZoomCalc D.G D.G.Head D.Geo DSL Rotate T.Glide

variable [Zoom]

theorem az_level {b : Ann K} {w} (hb : b.Regular w) (t z : K) (x : K4) :
    b.level ((Iso.az t z).pos x) = b.level x := by
  rw [az_pos, Ann.level, hb.pitch_time, hb.pitch_rot]
  rfl

theorem az_admit {b : Ann K} {w} (hb : b.Regular w) (t z : K)
    {d : D.Dial K} {r x} (hx : d.Admit b r x) :
    d.Admit b r ((Iso.az t z).pos x) := by
  rwa [az_pos,D.Dial.admit_shift hb]

variable [Request] [Design] [Forecast]

private theorem prices_agree {y z : Slip} (hs : y.SendsTo z) :
    z.dialPrices = y.nextDialPrices :=
  Slip.dialPrices_step y z hs.age_ne_zero hs.page hs.old hs.x

private theorem dial_agree {y z : Slip} (hs : y.SendsTo z) :
    z.dial = y.nextDial :=
  congrArg _ (prices_agree hs)

variable [Widget] [Block] [Relay.Press] [T.Disk.Engine]

/-- No outer lamps meeting the previous transition area. -/
def OffStage (z : Brochure) (q : Survey) : Prop :=
  ∀ a ∈ outer (all z q), ∀ e v x, Lamp ((z.stave q a v).wing e) x →
    z.slip.dial.Admit z.hall.ann 810 x →
    5 * z.slip.dial.W < |z.hall.level x|

variable {y : Ticket} {z : Brochure} {q : Survey}
variable (hi : y.filmIssue.Credible) (hb : z.hall.ann = y.hall.ann) (hs : y.slip.SendsTo z.slip)
include hi hb hs

private theorem dark (h : OffStage z q) {a} (ha : a ∈ outer (all z q)) (e v t j)
    {x} (hx : x ∈ y.filmIssue.area)
    (hl : Lamp ((z.stave q a v).wing e) ((Iso.az t j).pos x)) : False := by
  have r := h a ha e v _ hl
  change _ → 5 * _ < |z.hall.ann.level _| at r
  rw [dial_agree hs,hb,az_level hi.regular] at r
  exact (r (az_admit hi.regular _ _ hx.1)).not_ge (LongBand.width hx)

variable [Relay.Head] [D.Geo.Pair] [Wind] [ChartTheory]
variable [Pen.Press] [Camera] [Flute] [Heads]
variable [D.E.Size] [Maker] [Office] [Company]

theorem License.earlier {P t σ} (h : License z q P t σ) (hc : q.mild) (hoff : OffStage z q) :
    Earlier P t y.filmIssue (folio z q) (all z q) := by
  intro a ha e
  rcases inner_or_outer ha with ha | ha
  · obtain ⟨l,r⟩ := h.inside
    rw [Company.eye]
    refine portrait hi ((r.bill ha).funded e) hb (dial_agree hs) ?_ ?_ ?_ _
    · exact congrArg D.Dial.pi (prices_agree hs)
    · change |(row a).fee z.slip| ≤ D.Depth.D0 y.slip.x
      have seq : z.slip.Sequence := l.fresh.seq
      rw [abs_of_pos (seq.fee_pos _),inner_high ha hc,Row.fee,prices_agree hs]
      exact (mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)).le
    · change |(row a).k| ≤ (4 : K)
      rw [inner_high ha hc]
      change |(1 : K)| ≤ 4
      norm_num
  · left
    intro n sky b hx
    by_contra hl
    refine dark hi hb hs hoff ha e (sky 2) (sky 0) (sky 1) hx ⟨b, Visible.pos ⟨n,hl⟩, ?_⟩
    change _ = (wind sky).pos ((wind sky).symm.pos _)
    rw [Iso.pos_pos_symm]

end

/-! ## Guest motion

Even turning with the guest chord is tiny on this year's scales;
meridian admission applies with the same thresholds. The stronger
directional property in shallow depth comes directly from transmission
on the coils. -/

open ZoomCalc D.G D.G.Head D.Geo DSL T.Glide

variable [Zoom]

theorem admit_sight {d : D.Dial K} {b : Ann K} {w} (hb : b.Regular w)
    {x y} (h : Sight b x y) (r) : d.Admit b r x ↔ d.Ap b r y := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  exact D.Dial.admit_chart hb hq

variable [Request] [Design] [Forecast] {i : Issue} {x y : K4}

namespace LongBand

theorem step
    (hi : i.Credible)
    (hx : x ∈ i.area) (hy : y ∈ i.area)
    (hd : i.h.level y ≤ 0.19e-6 * i.d.W → i.h.level x ≤ i.h.level y)
    {j k} (hj : Sight i.ann x j) (hk : Sight i.ann y k)
    (hp : Price (depth i) (j-k)) :
    Step i x y := by
  have lap {x} (hx : x ∈ i.area) : LapEq i.y.dial.lipDiam (i.h.level x) 0 := by
    have p := (scalePrice (W_price i) (Price.ofNat 5)).of_abs_le
      ((width hx).trans (le_abs_self _))
    exact lap_zero (p.high (by rw [i.y.prices_a]; eprice [i.y.pos])) i.y.lip_price.low
  have le : 5 * i.d.W ≤ 10 * i.d.W :=
    mul_le_mul_of_nonneg_right (by norm_num) (W_pos i).le
  refine ⟨(width hx).trans le,(width hy).trans le,hd,?_,lap hy,lap hx,k,j,hk,hj,?_⟩
  · intro r
    rw [admit_sight hi.regular hj,admit_sight hi.regular hk]
    have p : High i.y.dialPrices.Δ (j-k) :=
      hp.high (by rw [i.y.prices_room]; eprice [i.y.pos])
    exact ⟨fun h => h.perturb i.y.dial_Δ_pos.le i.y.dial_Δ.low p.sub_symm,
      fun h => h.perturb i.y.dial_Δ_pos.le i.y.dial_Δ.low p⟩
  · refine .of_high (hp.high ?_).sub_symm (i.y.ℓ_price .lip).low
    rw [Row.fee,i.y.prices_a]
    eprice [i.y.pos]

variable [Camera] [Jump]

theorem swoop {a : (photo i).Album} (hi : i.Credible) (ha : a.Valid)
    {j : Seat} (hs : Swoop (a.coil j).wing y x) : Step i x y := by
  have h := ha.tuned j
  obtain ⟨_,_,hy,hx,d⟩ := h.angular hs
  refine step hi (lamp ha _ hs.lamp_stop) (lamp ha _ hs.lamp_start) ?_ hx hy ?_
  · intro l
    refine h.shallow hs (.inl (l.trans ?_))
    change _ ≤ Signals.cut _ * (photo i).diam
    rw [diam]
    refine mul_le_mul_of_nonneg_right ?_ (W_pos i).le
    unfold Signals.cut
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (Signals.C_range _).1 (by norm_num))
  · rw [← fee]
    exact (scalePrice h.pattern.length (Price.ofNat 6)).of_abs_le (d.trans (le_abs_self _))

end LongBand

open LongBand

variable [Pen.Press] [Camera] [Flute] [Heads]
variable [CameraLaw] [D.E.Size] [Maker] [Office] [Company] [Jump]

/-- The move relation of the envelope calculation has the shallow
motion property used in the itinerary. -/
theorem step_move (hi : i.Credible) (hm : Office.move i x y) : Step i x y := by
  obtain ⟨a,ha⟩ := CameraLaw.album (photo i) (hi.ready.picture 0)
  rw [Company.move] at hm
  obtain ⟨j,l,s,t,h⟩ := hm
  rw [roll_east hi a] at h
  obtain ⟨rfl,rfl,-,hz,hp⟩ := h
  have hl := (ha.tuned j).legal (ha.fits j) (fun _ _ => rfl)
  exact swoop hi ha (hz.swoop hl.aperture hp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

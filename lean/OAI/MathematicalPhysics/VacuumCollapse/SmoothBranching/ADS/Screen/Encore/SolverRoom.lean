module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepWinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Coda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ToneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI

/-!
# The matching solver setting

ADS qscreen. Walkthrough:

* A `Booth` is an individual setup, at the chosen axes, ready to
  run one of the nonlinear solves or a linear solve. We fix
  the calibration marks and control, if any; and a regular filling
  as reference.
* A `Room` is a family of such, with validity and regularity data.
  It includes an analytic palette plan. The family could track
  motions, compare orbits, or e.g. be a single setup with a plan.
* `Room.Outfit` describes a candidate state, and `State` requires
  in addition calibration, kinematics and wall conditions.
* A family of equations like the residual of a state (including
  momentum) has a type `Score`.
* We prove the basic properties here for an `Outfit`. Then we study
  scores, and show the actual residual has the required structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

open Kiosk

variable {X Rx : Type} [Reps X Rx]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

section Room

structure Booth where
  s : Strip
  T : K
  σ : Speed
  b : Baton
  G : LabTen
  N : Panel
  χ : Signal

abbrev rich (k : ℝ) : ℝ := lumen / 2 - (c 121 : ℝ) * k
abbrev spin : ℝ := lumen - (Bb + Jj)

/-- Control requirements. -/
structure Consent (S : Scope X) (N : Panel) (z : ℝ) (χ : X → Signal) : Prop where
  tone : ∀ x ∈ S.F.dom, Kiosk.Tone N (χ x)
  cost : ∀ x ∈ S.F.dom, SigCost z (χ x)
  scan : ∀ x ∈ S.F.dom, ∀ T, SigScan N (χ x) T (scanWidth (S.F.plan x) T)
  motion : UseTone S.F χ
  agree {x y r} : S.sync x y r → χ x = χ y

/-- Reference before setting up the calibration. -/
structure Reference (S : Scope X) (G : X → LabTen) (ω : X → K) : Prop where
  fast : ∀ x ∈ S.F.dom, Price (rich S.F.k) (S.σ x)
  master : S.Master (rich S.F.k) G
  centered : ∀ x ∈ S.F.dom, Centered (G x)
  lapse : S.Item (rich S.F.k) (fun x => lapse (G x) - 1)
  center : S.Item (rich S.F.k) (fun x => centerConn (G x))
  var : S.Item 0 ω
  conn : ∀ x ∈ S.F.dom, centerConn (G x) = ω x • (fun i => S.Q x i 2)
  scale : ∀ x ∈ S.F.dom, ExactPrice spin (ω x)

structure Room (X : Type) [Reps X Rx] extends Scope X where
  D : ℝ
  G : X → LabTen
  ω : X → K
  L : X → K → K
  N : Panel
  χ : X → Signal
  valid : toScope.Valid 15
  busy : F.dom.Nonempty
  budget : Budget F.k D
  buffer : Price (-(D / 10)) T
  ref : Reference toScope G ω
  bell : toScope.Bell 0 L
  lap : ∀ x ∈ F.dom, ∀ t, Price life (L x t - lapse (G x))
  worthy : N.q.Worthy
  width : w = N.q.width
  consent : Consent toScope N PierceCost χ
  rest {x f} : N.marks ≠ none → F.paths x f → f = fun _ => id

abbrev Songbook (X : Type) := X → Act
abbrev Tune (X : Type) := X → Burden × WallTen

def bookG (a : Songbook X) := fun x => (a x).sound.1
def knob (a : Songbook X) := fun x => (a x).sound.2
def tilt (a : Songbook X) := fun x => (a x).alpha
def strings (τ : Tune X) := fun x => (τ x).1.1
def winds (τ : Tune X) := fun x => (τ x).1.2
def brass (τ : Tune X) := fun x => (τ x).2

namespace Room
variable (R : Room X)

abbrev q := R.N.q
abbrev k := R.F.k

def b (x : X) : Baton := ⟨R.Q x, R.ω x, R.L x⟩

def booth (x : X) : Booth := ⟨R.F.strip x, R.T, R.σ x, R.b x, R.G x, R.N, R.χ x⟩

def localPair (a : Songbook X) (x : X) : Pair := here (R.Q x) (a x).sound

def rate (a : Songbook X) (x : X) := leadRate (R.b x) (tilt a x)

structure Outfit (j : ℝ) (a : Songbook X) : Prop where
  heat : Heat j
  line : R.Line ftn j 0 0 (bookG a - R.bg)
  knows : R.Knows 0 (knob a)
  even : ∀ x ∈ R.F.dom, EvenK (knob a x)
  angle : R.Bell 0 (tilt a)
  beat : R.Bell 0 (R.rate a)
  bands : ∀ x ∈ R.F.dom, Bands R.q R.D (R.G x) (R.b x) (a x)

structure State (j : ℝ) (a : Songbook X) : Prop extends R.Outfit j a where
  tuned : R.OnTune (bookG a)
  fits : ∀ x ∈ R.F.dom, Fits R.q (R.localPair a x)
  cal : ∀ x ∈ R.F.dom, Cal R.N (R.localPair a x)

structure Score (j v : ℝ) (τ : Tune X) : Prop where
  heat : Heat j
  field : R.Lyric ftn j 2 v (strings τ)
  knows : R.Knows v (winds τ)
  even : ∀ x ∈ R.F.dom, EvenK (winds τ x)
  hymn : R.Hymn v (brass τ)

def Compatible (a : Songbook X) (τ : Tune X) : Prop :=
  ∀ x ∈ R.F.dom, Kiosk.Compatible (R.σ x) (R.Q x) (a x).sound (τ x).1

/-! ## The setting -/

variable {j j' : ℝ} {x : X}

theorem dollars :
    1 ≤ R.k ∧ 10 * R.k ≤ R.D ∧ R.D ≤ (s 500 : ℝ) :=
  ⟨by price [R.valid.family.lower], by price [R.budget.low], R.budget.high⟩

theorem cash :
    1 ≤ R.k ∧ 10 * R.k ≤ R.D ∧ R.D ≤ (s 500 : ℝ) ∧
      R.w = R.q.width ∧ 0 ≤ R.q.width ∧ R.w ≤ R.D := by
  price [R.dollars, R.width, R.valid.width_lo, R.valid.width_hi, R.budget.low]

theorem toll_le : toll R.k ≤ rich R.k := by price [R.dollars]

theorem rich_pos : 0 < rich R.k := by price [R.dollars]

theorem rate_price (hx : x ∈ R.F.dom) : Price 0 (R.ω x) := R.ref.var.item.price x hx

theorem lapse_one (hx : x ∈ R.F.dom) (t) :
    Price (lumen / 4) (R.L x t - 1) :=
  ((R.lap _ hx t).mono (by price [])).sub_trans
    ((R.ref.lapse.item.price _ hx).mono (by price [R.dollars]))

theorem vary (hx : x ∈ R.F.dom) (t t') :
    Price life (R.L x t - R.L x t') :=
  (R.lap _ hx t).sub_trans (R.lap _ hx t').sub_symm

theorem d0 (hx : x ∈ R.F.dom) : Price 0 (R.σ x).d0 :=
  (Speed.price_iff.mp (R.valid.speed.price _ hx)).1

theorem mass : Price 0 R.q.mass := by zprice [R.worthy.mass]

theorem braceOps [BraceTheory] : BraceOps R.q cycle :=
  BraceTheory.ops R.worthy.toShape Coda.cycle_pos

theorem scope (hj : Heat j) : R.Valid j :=
  { R.valid with heat := hj, range := fun x hx => { R.valid.range x hx with heat := hj } }

theorem strike (hj : Heat j) : R.Strike j :=
  ⟨R.scope hj, fun x hx => (R.ref.fast x hx).mono (by price [R.dollars])⟩

theorem hall (hj : Heat j) (hx : x ∈ R.F.dom) : Hall (R.range x) j R.D :=
  ⟨⟨R.budget, (R.scope hj).range x hx⟩, R.buffer⟩

theorem seat (hx : x ∈ R.F.dom) : Hall (R.range x) 15 R.D :=
  R.hall R.valid.heat hx

theorem seating (hx : x ∈ R.F.dom) : Seating ftn (R.Q x) :=
  (R.seat hx).seating

theorem setup (hj : Heat j) (hx : x ∈ R.F.dom) :
    Band.Setup R.q (R.range x) j R.D (R.b x) where
  worthy := R.worthy
  valid := (R.scope hj).range x hx
  axes := rfl
  width := R.width
  budget := R.budget
  omega := R.rate_price hx
  lapse := R.bell.rings.bell x hx
  lap := R.lapse_one hx
  vary t t' := (R.vary hx t t').mono (by price [])

theorem band [BandTheory] (hj : Heat j) (hx : x ∈ R.F.dom) :
    Band.Tones R.q (R.range x) j R.D (R.b x) :=
  BandTheory.tones (R.setup hj hx)

variable [ToneTheory]

theorem tones (hj : Heat j) : R.Tones ftn j := (R.strike hj).tones full

theorem Gsong (hj : Heat j) : R.Song ftn j (rich R.k) R.G :=
  (R.tones hj).master_song R.ref.master R.rich_pos

theorem Gkey : R.OnKey ftn R.G :=
  (R.tones R.valid.heat).master_key R.ref.master R.rich_pos

theorem bgLyric (hj : Heat j) : R.Lyric ftn j 0 0 R.bg :=
  (R.tones hj).song_lyric
    ((R.tones hj).master_song ((R.tones hj).bg_master 1) zero_lt_one)

theorem Gbg (hx : x ∈ R.F.dom) (θ) {y} (hy : y ∈ kTube) :
    Price (rich R.k) (R.G x θ y - R.bg x θ y) :=
  R.ref.master.metric.bulk.price x hx θ y hy

theorem reserve_pos : 0 < reserve R.k := by price [R.dollars]

/-! ## A candidate state -/

theorem half (hj : Heat j) (hx : x ∈ R.F.dom) {y}
    (hy : y ∈ kTube) (hX : 1 / 2 ≤ xRat (R.F.strip x) j y) : y ∈ outerBand R.D :=
  (R.hall hj hx).outer_of hy
    (show ¬ High 0 (xRat (R.F.strip x) j y) by kgrow [hX])

variable {R} {a : Songbook X}
variable [HearTheory] [BandTheory] [Kin.BridgeTheory]

namespace Outfit
variable (h : R.Outfit j a)
include h

theorem reheat (hj : Heat j') (hle : j ≤ j') : R.Outfit j' a :=
  { h with heat := hj, line := h.line.reheat (R.scope h.heat) full hj hle }

theorem scope : R.Valid j := R.scope h.heat

theorem seat (hx : x ∈ R.F.dom) : Hall (R.range x) j R.D := R.hall h.heat hx

theorem tones : R.Tones ftn j := R.tones h.heat

theorem lyric : R.Lyric ftn j 0 0 (bookG a) := by
  simpa only [sub_add_cancel] using h.tones.add_lyric h.line.toLyric (R.bgLyric h.heat)

theorem field : R.Full j 0 (bookG a) := h.lyric.field_zero

theorem fieldAt (hx : x ∈ R.F.dom) : (R.range x).Full j 0 (bookG a x) :=
  h.field.eval h.scope full _ hx

theorem angleAt (hx : x ∈ R.F.dom) : Angle (R.range x) (tilt a x) :=
  ⟨h.angle.rings.bell _ hx,
    fun t => ((h.bands _ hx).tilt t).mono (by price [R.dollars])⟩

theorem well (hx : x ∈ R.F.dom) :
    WellTempered R.q (R.range x) j R.D (R.b x) (bookG a x) (tilt a x) where
  full := h.fieldAt hx
  symm := h.lyric.symm _ hx
  angle := h.angleAt hx
  near y hy := ((h.bands _ hx).inner y hy).mono (by price [R.dollars])

theorem wave (hx : x ∈ R.F.dom) :
    Wavelet R.q (R.range x) j R.D (R.b x) (bookG a x) (tilt a x) :=
  (R.band h.heat hx).tone (h.well hx)

theorem outer (hx : x ∈ R.F.dom) (θ) {y} (hy : y ∈ outerBand R.D) :
    Price (rich R.k) (bookG a x θ y - R.bg x θ y) :=
  (((h.bands _ hx).outer θ y hy).mono (by price [R.dollars])).sub_trans
    (R.Gbg hx θ hy.1)

theorem det_outer (hx : x ∈ R.F.dom) (θ) {y} (hy : y ∈ outerBand R.D) :
    Price (reserve R.k) ((bookG a x θ y).det - (kBg y).det) :=
  Price.det_sub_unit
    ((h.fieldAt hx).price θ y ((R.seat hx).out hy))
    ((h.tones.kBg_field.eval h.scope full _ hx).price θ y ((R.seat hx).out hy))
    (((h.outer hx θ hy).mono (by price [R.dollars])).sub_trans
      (h.tones.bg_close _ hx θ y hy.1))

theorem song : R.Song ftn j (rich R.k) (bookG a) where
  line := h.line
  outer x hx θ _ hy hX := h.outer hx θ (R.half h.heat hx hy.2.2 hX)
  det := by
    obtain ⟨p, hp, d⟩ := BandTheory.det R.worthy
    refine ⟨min p (reserve R.k), lt_min hp R.reserve_pos, fun x hx θ y hy => ?_⟩
    have ht := ((h.tones.det_field h.field).sub
      (h.tones.det_field h.tones.kBg_field) h.scope full).eval h.scope full _ hx
    exact ((h.seat hx).test ht
      (fun φ _ hz => (h.det_outer hx φ hz).mono (min_le_right ..))
      (fun z hz => (d (R.setup h.heat hx) (h.well hx) 0 z hz).mono (min_le_left ..))
      ).price θ y hy

theorem det (hx : x ∈ R.F.dom) (θ) (y) (hy : y ∈ fieldSet ftn) :
    ExactPrice 0 (bookG a x θ y).det := by
  obtain ⟨p, hp, d⟩ := h.song.det
  have hd := d x hx θ y hy
  have hk := (Echo.Trim.kBg_crate (Echo.Trim.space_tube hy.2.2)).det
  zprice [hp, hd, hk]

theorem tollSong : R.Song ftn j (toll R.k) (bookG a) :=
  h.song.mono R.toll_le

theorem key : R.OnKey ftn (bookG a) := by
  rintro r (⟨-, rfl⟩|⟨bad, -⟩)
  · exact fun _ hx => (h.wave hx).timelike
  · exact (pm.ne' bad).elim

theorem fit (hx : x ∈ R.F.dom) :
    FitG (R.σ x) gate (bookG a x) :=
  h.tones.fit_song h.song h.key (.inl ⟨rfl, rfl⟩) x hx

theorem hymn : R.Hymn (rich R.k) (R.drive (bookG a)) :=
  h.tones.drive h.song R.toll_le

end Outfit

/-! ## Bundling up the bulk and screen -/

structure Sheet (R : Room X) (j v : ℝ) (u : X → Burden) : Prop where
  lyric : R.Lyric ftn j 0 v (fun x => (u x).1)
  knows : R.Knows v (fun x => (u x).2)
  even : ∀ x ∈ R.F.dom, EvenK (u x).2

theorem Outfit.sheet (h : R.Outfit j a) : R.Sheet j 0 (fun x => (a x).sound) :=
  ⟨h.lyric, h.knows, h.even⟩

variable [HearReelTheory] {v : ℝ}

theorem knows_wide {f : X → Dials} (h : R.Knows v f) (hx : x ∈ R.F.dom) :
    WideK cycle R.w (f x) :=
  ((R.seat hx).valid.knows_cabin_iff.mp (h.knows _ hx)).1

theorem knows_cost {f : X → Dials} (h : R.Knows v f) (hx : x ∈ R.F.dom) :
    CostK v (f x) :=
  ((R.seat hx).valid.knows_cabin_iff.mp (h.knows _ hx)).2.1

namespace Sheet
variable {u : X → Burden} (h : R.Sheet j v u) (hj : Heat j) (hx : x ∈ R.F.dom)
include h

theorem field : R.Full j v (fun x => (u x).1) := h.lyric.field_zero

include hj hx

theorem fieldAt : (R.range x).Full j v (u x).1 :=
  h.field.eval (R.scope hj) full _ hx

theorem cost : Coda.CostB v (u x) :=
  ⟨by rw [← field_shell]; exact (h.fieldAt hj hx).price,
    knows_cost (x := x) (f := fun x => (u x).2) h.knows hx⟩

theorem neat : NeatB ftn (u x) := by
  have z := (R.tones hj).output h.lyric (.inl ⟨rfl, rfl⟩) x hx
  refine ⟨z.toSmoothT, z.symm, z.deck, z.invt, fun θ y hy => ?_,
          (knows_wide h.knows hx).neat, h.even x hx⟩
  have w := R.hall hj hx
  rw [← w.ship.lab_cabin y]
  exact w.neutral (h.fieldAt hj hx) (w.cabin_test ((w.ship.cabin_mem _).mpr hy)) θ

theorem local_even : EvenPair (here (R.Q x) (u x)) :=
  ((cabin_ops (R.seating hx) small).dome (h.neat hj hx)).2

theorem local_cost : Cost v (here (R.Q x) (u x)) :=
  Coda.cost_here (R.seating hx) (h.cost hj hx)

theorem wide : Wide cycle R.q.width (here (R.Q x) (u x)) := by
  rw [← R.width]
  exact ⟨((h.fieldAt hj hx).mantle.inner (R.hall hj hx).valid).wide,
    knows_wide h.knows hx,
    ((cabin_ops (R.seating hx) small).dome (h.neat hj hx)).1.sym⟩

end Sheet

abbrev loop (R : Room X) := R.reel R.valid

theorem Sheet.loop {u} (h : R.Sheet j v u) (hj : Heat j) :
    R.loop.PairF .base v (fun x => here (R.Q x) (u x)) :=
  ⟨h.field.mantle.inner (R.scope hj), R.valid.knows_iff.mp h.knows⟩

namespace Outfit
variable (h : R.Outfit j a) (hx : x ∈ R.F.dom)
include h hx

theorem wide : Wide cycle R.q.width (R.localPair a x) :=
  h.sheet.wide h.heat hx

theorem tracking : CostF (lumen / 4) ((R.localPair a x).1 - R.q.g) :=
  fun y hy => (h.wave hx).pilot y ((R.seat hx).cabin_test hy)

theorem reliable : Reliable R.q cycle (R.localPair a x) :=
  ⟨h.wide hx, h.sheet.local_cost h.heat hx,
    fun y hy => (h.tracking hx y hy).high (by price [])⟩

theorem rest : Cost (lumen / 4) (R.localPair a x - restPair R.q) := by
  refine ⟨h.tracking hx, ?_⟩
  rintro ⟨t, n⟩
  have ht : Price (lumen / 4) (readK (R.localPair a x).2 (t, n) - readK (R.b x).setting (t, n)) :=
    ((h.bands x hx).knob t n).mono (by price [R.dollars])
  have hk : Price (lumen / 4) (ftn * R.ω x - 0) := by zprice [R.rate_price hx]
  show Price _ (readK (R.localPair a x).2 (t, n) - Knob.point n stand)
  exact ht.sub_trans ⟨Price.zero.sub Price.zero, R.lapse_one hx _, hk⟩

theorem near : NearPilot R.q (R.localPair a x) := by
  let n := KSph.toSph (0 : KV 3)
  have ht (t) : Price life
      (readK (R.localPair a x).2 (t, n) - readK (R.b x).setting (t, n)) :=
    ((h.bands x hx).knob t n).mono (by price [R.dollars])
  have hs (t) : Price life (dialL (R.localPair a x).2 t - R.L x (ftn * t)) :=
    (ht t).snd.fst
  refine ⟨(h.reliable hx).cost, fun y hy => (h.tracking hx y hy).mono (by price []),
    fun t => ((h.rest hx).screen (t, n)).snd.fst.mono (by price []),
    fun t => ((hs t).sub_trans ((R.vary hx _ _).sub_trans (hs 0).sub_symm)).mono (by price []),
    fun t => ?_⟩
  have hv : Price life (dialV (R.localPair a x).2 t - ftn * R.ω x) :=
    (ht t).snd.snd
  zprice [hv, R.rate_price hx]

omit hx
theorem wind [WinderTheory] :
    R.loop.PairF .base (-braceFee R.q) (fun x => brace R.q (R.localPair a x)) :=
  WinderTheory.wind R.worthy.toShape R.width (h.sheet.loop h.heat)
    (fun _ y hy => (h.reliable hy.2).close y hy.1)

end Outfit

namespace State
variable (h : R.State j a)
include h

theorem reheat (hj : Heat j') (hle : j ≤ j') : R.State j' a :=
  { h with toOutfit := h.toOutfit.reheat hj hle }

theorem inside (hx : x ∈ R.F.dom) :
    Inside R.N (R.σ x) (R.Q x) (a x).sound where
  worthy := R.worthy
  axes := (R.seating hx).axes
  fit := h.fit hx
  cleanG := h.tuned _ hx
  neat := h.sheet.neat h.heat hx
  fits := h.fits _ hx
  wide := h.wide hx
  cal := h.cal _ hx

theorem coda (hx : x ∈ R.F.dom) :
    Coda.Setup R.N (R.σ x) (R.Q x) (a x).sound (R.χ x) PierceCost :=
  ⟨(h.inside hx).ready, h.reliable hx, R.d0 hx,
    R.seating hx, R.consent.tone _ hx, R.consent.cost _ hx⟩

end State

end Room

end Room

/-!
# Scores

For the full residual of the matching problem: arithmetic, price
tests, interpretation in the cabin. ADS qscreen.
-/

section Score

variable {v w : ℝ}

/-! ## Knob arithmetic -/

theorem costK_iff {f : Dials} : CostK v f ↔ Price v f :=
  ⟨fun h t => ⟨fun n => (h (t, n)).fst, (h (t, KSph.toSph 0)).snd⟩,
   fun h p => ⟨(h p.1).fst p.2, (h p.1).snd⟩⟩

theorem evenK_zero : EvenK 0 := fun _ _ => rfl

theorem evenK_add {a b} (ha : EvenK a) (hb : EvenK b) : EvenK (a + b) :=
  fun t n => congrArg₂ (· + ·) (ha t n) (hb t n)

theorem evenK_smul {a} (ha : EvenK a) (z : K) : EvenK (z • a) :=
  fun t n => congrArg (z • ·) (ha t n)

/-! ## Wall families -/

variable {S : Scope X} {p q : X → WallTen}

theorem hymn (hf : S.F.Face v p) (hs : ∀ x ∈ S.F.dom, SignalW (p x))
    (ha : ∀ {x y r}, S.sync x y r → AgreeW r (p x) (p y)) :
    S.Hymn v p where
  face := hf
  deck x hx := (hs x hx).deck
  agree := ha
  signal := hs

theorem hymn_reprice (hp : S.Hymn v p) (h : ∀ x ∈ S.F.dom, Price w (p x)) :
    S.Hymn w p :=
  hymn (hp.face.reprice h) hp.signal hp.agree

variable [PhasePaletteTheory]

theorem hymn_zero : S.Hymn v 0 :=
  hymn Family.Face.zero (fun _ _ => .zero) (fun _ _ _ _ => rfl)

theorem hymn_add (hp : S.Hymn v p) (hq : S.Hymn v q) : S.Hymn v (p + q) :=
  hymn (hp.face.add hq.face) (fun x hx => (hp.signal x hx).add (hq.signal x hx))
    (fun h _ _ hr => congrArg₂ (· + ·) (hp.agree h hr) (hq.agree h hr))

theorem hymn_smul (hp : S.Hymn v p) {z : K} (hz : Price w z) :
    S.Hymn (w + v) (z • p) :=
  hymn (hp.face.const_smul hz) (fun x hx => (hp.signal x hx).smul z)
    (fun h _ _ hr => congrArg (z • ·) (hp.agree h hr))

theorem hymn_neg (hp : S.Hymn v p) : S.Hymn v (-p) := by
  simpa only [neg_one_smul, zero_add] using hymn_smul hp Price.one.neg

theorem hymn_sub (hp : S.Hymn v p) (hq : S.Hymn v q) : S.Hymn v (p - q) := by
  rw [sub_eq_add_neg]
  exact hymn_add hp (hymn_neg hq)

/-! ## Arithmetic -/

variable [HearTheory] [ToneTheory] {j j' : ℝ}

theorem knob_smul {f : X → Dials} (h : S.Knows v f)
    {z : K} (hz : Price w z) (hs : S.Valid j) :
    S.Knows (w + v) (z • f) :=
  h.bell_smul (f := fun _ _ => z) ⟨.const hz, fun _ => rfl⟩ hs

/-- Drop one radial weight. -/
theorem downstep {n : ℕ} {f} (h : S.Lyric ftn j (n + 1) v f)
    (hs : S.Strike j) :
    S.Lyric ftn j n (v - life) f := by
  have hu := (hs.tones full).smul_lyric (h.lower_mass hs full)
    (show Price (-life) ftn⁻¹ by zprice [])
  rw [inv_smul_smul₀ pm.ne'] at hu
  exact hu.mono (by price [])

theorem down2 {f} (h : S.Lyric ftn j 2 v f)
    (hs : S.Strike j) :
    S.Lyric ftn j 0 (v - 2 * life) f :=
  (downstep (downstep h hs) hs).mono (by price [])

namespace Room
variable [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable {R : Room X} {x : X} {u f : X → Burden} {τ τ' : Tune X}

namespace Sheet

theorem mono (h : R.Sheet j v u) (hw : w ≤ v) : R.Sheet j w u :=
  ⟨h.lyric.mono hw, h.knows.mono hw, h.even⟩

theorem zero (hj : Heat j) : R.Sheet j v 0 :=
  ⟨(R.tones hj).zero_lyric, Scope.Knows.zero R.valid, fun _ _ => evenK_zero⟩

theorem add (h : R.Sheet j v u) (g : R.Sheet j v f) (hj : Heat j) :
    R.Sheet j v (u + f) :=
  ⟨(R.tones hj).add_lyric h.lyric g.lyric, h.knows.add g.knows R.valid,
    fun x hx => evenK_add (h.even x hx) (g.even x hx)⟩

theorem smul (h : R.Sheet j v u) {z : K} (hz : Price w z) (hj : Heat j) :
    R.Sheet j (w + v) (z • u) :=
  ⟨(R.tones hj).smul_lyric h.lyric hz, knob_smul h.knows hz R.valid,
    fun x hx => evenK_smul (h.even x hx) z⟩

theorem neg (h : R.Sheet j v u) (hj : Heat j) : R.Sheet j v (-u) := by
  simpa only [neg_one_smul, zero_add] using h.smul Price.one.neg hj

theorem sub (h : R.Sheet j v u) (g : R.Sheet j v f) (hj : Heat j) :
    R.Sheet j v (u - f) := by
  rw [sub_eq_add_neg]
  exact h.add (g.neg hj) hj

theorem reprice (h : R.Sheet j v u) (hj : Heat j)
    (hc : ∀ x ∈ R.F.dom, Coda.CostB w (u x)) : R.Sheet j w u where
  lyric := { h.lyric with
    field := by
      rw [pitch_zero]
      exact h.field.reprice (R.scope hj) full
        (by rw [field_shell]; exact fun x hx => (hc x hx).bulk) }
  knows := h.knows.reprice (fun x hx => costK_iff.mp (hc x hx).screen)
  even := h.even

theorem score (h : R.Sheet j v u) (hp : R.Hymn v p) (hj : Heat j) :
    R.Score j v (fun x => (u x, p x)) :=
  ⟨hj, h.lyric.raise (R.scope hj) full (by decide), h.knows, h.even, hp⟩

end Sheet

namespace Score

theorem mono (h : R.Score j v τ) (hw : w ≤ v) : R.Score j w τ :=
  ⟨h.heat, h.field.mono hw, h.knows.mono hw, h.even, h.hymn.mono hw⟩

theorem reheat (h : R.Score j v τ) (hk : Heat j') (hle : j ≤ j') : R.Score j' v τ :=
  { h with heat := hk, field := h.field.reheat (R.scope h.heat) full hk hle }

theorem wall (hp : R.Hymn v p) (hj : Heat j) :
    R.Score j v (fun x => (0, p x)) :=
  (Sheet.zero hj).score hp hj

theorem zero (hj : Heat j) : R.Score j v 0 := wall hymn_zero hj

theorem add (h : R.Score j v τ) (g : R.Score j v τ') : R.Score j v (τ + τ') :=
  ⟨h.heat, (R.tones h.heat).add_lyric h.field g.field, h.knows.add g.knows R.valid,
    fun x hx => evenK_add (h.even x hx) (g.even x hx), hymn_add h.hymn g.hymn⟩

theorem smul (h : R.Score j v τ) {z : K} (hz : Price w z) :
    R.Score j (w + v) (z • τ) :=
  ⟨h.heat, (R.tones h.heat).smul_lyric h.field hz, knob_smul h.knows hz R.valid,
    fun x hx => evenK_smul (h.even x hx) z, hymn_smul h.hymn hz⟩

theorem neg (h : R.Score j v τ) : R.Score j v (-τ) := by
  simpa only [neg_one_smul, zero_add] using h.smul Price.one.neg

theorem sub (h : R.Score j v τ) (g : R.Score j v τ') : R.Score j v (τ - τ') := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem sheet (h : R.Score j v τ) : R.Sheet j (v - 2 * life) (fun x => (τ x).1) :=
  ⟨down2 h.field (R.strike h.heat), h.knows.mono (by price []), h.even⟩

variable (h : R.Score j v τ)
include h

theorem neat (hx : x ∈ R.F.dom) : NeatB ftn (τ x).1 := h.sheet.neat h.heat hx

theorem reprice
    (hf : ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ fieldSet ftn,
      Price w (rhoDisk y ^ 2 • strings τ x θ y))
    (hk : ∀ x ∈ R.F.dom, Price w (winds τ x))
    (hp : ∀ x ∈ R.F.dom, Price w (brass τ x)) :
    R.Score j w τ where
  heat := h.heat
  field := { h.field with field := h.field.field.reprice (R.scope h.heat) full hf }
  knows := h.knows.reprice hk
  even := h.even
  hymn := hymn_reprice h.hymn hp

variable (hx : x ∈ R.F.dom)
include hx

theorem weighted : (R.range x).Full j v (pitch 2 (strings τ) x) :=
  h.field.field.eval (R.scope h.heat) full _ hx

theorem cost : Coda.CostB (v - 2 * life) (τ x).1 :=
  h.sheet.cost h.heat hx

theorem screen : Price v (winds τ x) :=
  (h.knows.knows x hx).price (R.valid.range x hx)

theorem percussion : Price v (brass τ x) :=
  h.hymn.face.price x hx

theorem fullAt : (R.range x).Full j (v - 2 * life) (strings τ x) :=
  h.sheet.fieldAt h.heat hx

theorem inner : IP R.D v (fromLoad (R.range x) (strings τ x)) :=
  fun _ hy => ((R.seat hx).load_price hy).mpr ((h.fullAt hx).price 0 _ ((R.seat hx).into hy))

theorem outer (θ) {y} (hy : y ∈ outerBand R.D) :
    Price (v - 2 * R.D) (strings τ x θ y) := by
  have hp : Price v (rhoDisk y ^ 2 • strings τ x θ y) :=
    (h.weighted hx).price _ _ ((R.seat hx).out hy)
  zprice [hy.2.1, hy.2.2, hp]

theorem cost_inner : Cost v (innerB ftn (R.Q x) (τ x).1) :=
  ⟨fun _ hy => h.inner hx _ ((R.seat hx).cabin_test hy),
    costK_iff.mpr (by exact h.screen hx)⟩

theorem wide : Wide cycle R.q.width (innerB ftn (R.Q x) (τ x).1) := by
  rw [← R.width]
  exact ⟨((h.fullAt hx).mantle.innerF (R.hall h.heat hx).valid).wide,
    knows_wide h.knows hx,
    ((cabin_ops (R.seating hx) small).inward (h.neat hx)).1.sym⟩

end Score

/-! ## Testing for a price, at hotter heat -/

def hotSet (R : Room X) (x : X) : Set (KV 4) :=
  {y ∈ fieldSet ftn | 1 ≤ xRat (R.F.strip x) 15 y}

theorem hot_outer (hx : x ∈ R.F.dom) : R.hotSet x ⊆ outerBand R.D :=
  fun _ hy => (R.seat hx).outer_hot hy.1.2.2 hy.2

/-- Individual tests, for use with the two-band sentinel principle. -/
structure Audible (R : Room X) (x : X) (w : ℝ) (τ : Burden × WallTen) : Prop where
  inner : IP R.D w (fromLoad (R.range x) τ.1.1)
  outer : ∀ θ, ∀ y ∈ R.hotSet x, Price w (τ.1.1 θ y)
  knob : Price w τ.1.2
  brass : Price w τ.2

namespace Audible

variable {t u : Burden × WallTen}

theorem mono (h : R.Audible x v t) (hw : w ≤ v) : R.Audible x w t where
  inner y hy := (h.inner y hy).mono hw
  outer θ y hy := (h.outer θ y hy).mono hw
  knob := h.knob.mono hw
  brass := h.brass.mono hw

theorem add (h : R.Audible x v t) (g : R.Audible x v u) :
    R.Audible x v (t + u) where
  inner := by
    rw [Prod.fst_add, Prod.fst_add, fromLoad_add]
    exact fun y hy => (h.inner y hy).add (g.inner y hy)
  outer θ y hy := (h.outer θ y hy).add (g.outer θ y hy)
  knob := h.knob.add g.knob
  brass := h.brass.add g.brass

theorem of_cost (hx : x ∈ R.F.dom) (hc : Coda.CostB v t.1) (hp : Price v t.2) :
    R.Audible x v t where
  inner _ hy := ((R.seat hx).load_price hy).mpr
    ((hc.bulk 0 _ (field_shell ▸ (R.seat hx).into hy)).mono (by price []))
  outer θ y hy := hc.bulk θ y (field_shell ▸ hy.1)
  knob := costK_iff.mp hc.screen
  brass := hp

end Audible

namespace Score

theorem audible (h : R.Score j v τ) (hx : x ∈ R.F.dom) :
    R.Audible x (v - 2 * R.D) (τ x) :=
  have hl : v - 2 * R.D ≤ v := by price [R.dollars]
  ⟨fun y hy => (h.inner hx y hy).mono hl, fun θ _ hy => h.outer hx θ (hot_outer hx hy),
    (h.screen hx).mono hl, (h.percussion hx).mono hl⟩

theorem test [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
    (h : R.Score j v τ) (hj : j < 15)
    (ht : ∀ x ∈ R.F.dom, R.Audible x w (τ x)) :
    R.Score j (w - 2 * R.D) τ := by
  have hl : w - 2 * R.D ≤ w := by price [R.dollars]
  refine h.reprice ?_ (fun x hx => ((ht x hx).mono hl).knob) (fun x hx => ((ht x hx).mono hl).brass)
  intro x hx
  suffices (R.range x).Full j (w - 2 * R.D) (pitch 2 (strings τ) x) by
    exact this.price
  have M := R.hall h.heat hx
  refine M.test_hot (h.weighted hx) R.valid.heat hj ?_ ?_
  · intro θ y hy hX
    change Price _ (rhoDisk y ^ 2 • strings τ x θ y)
    have hp : Price w (strings τ x θ y) := (ht x hx).outer θ y ⟨M.out hy, hX⟩
    zprice [hp, rho_price hy.1, hl]
  · intro y hy
    let z := toLab ftn (R.range x).Q y
    have hp : Price (w - 2 * life) (strings τ x 0 z) :=
      (M.load_price hy).mp ((ht x hx).inner y hy)
    have hr : Price (life - R.D) (rhoDisk z) := M.rho_in hy
    change Price _ (rhoDisk z ^ 2 • strings τ x 0 z)
    zprice [hp, hr]

end Score

variable {a : Songbook X}

theorem cabinOps (hx : x ∈ R.F.dom) : CabinOps ftn (R.Q x) :=
  cabin_ops (R.seating hx) small

namespace Compatible

theorem smul (h : R.Compatible a τ) (hs : R.Score j v τ) (ha : R.State j' a) (z : K) :
    R.Compatible a (z • τ) :=
  fun x hx =>
    (cabinOps hx).aligned_smul (ha.inside hx).neat (hs.neat hx) (h x hx) z

theorem neg (h : R.Compatible a τ) (hs : R.Score j v τ) (ha : R.State j' a) :
    R.Compatible a (-τ) := by
  simpa only [neg_one_smul] using h.smul hs ha (-1)

end Compatible

theorem Score.sep (h : ∀ v, R.Score j v τ) (hx : x ∈ R.F.dom) :
    SameB ftn (τ x).1 0 ∧ (τ x).2 = 0 :=
  ⟨Coda.sep fun v => by
     rw [sub_zero]
     exact ((h (v + 2 * life)).cost hx).mono (by price []),
   zero_of_price (fun v => (h v).percussion hx)⟩

end Room

end Score

/-!
# Residual in families

We keep the motion rules for the full residual. When there are
marks we require motions to have no retiming; this lets us use
the ordinary path rule for the controls.
-/

section Resident

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

namespace Room
variable {R : Room X} {j v : ℝ} {x : X} {a : Songbook X}

/-! ## Cabin configuration -/

abbrev clockWidth (R : Room X) (x : X) (T : K) := scanWidth (R.F.plan x) T

theorem knobWide {f : X → Dials} :
    R.Knows v f ↔
      (∀ y ∈ R.F.dom, (R.range y).Knows v (f y)) ∧
      JointK R.F.dom f ∧
      (∀ {a g}, R.F.paths a g → ∀ t n, Arc (fun z => readK (f (a z)) (g z t / ftn, n))) ∧
      (∀ {x y r}, R.sync x y r → f x = f y) :=
  ⟨fun h => ⟨h.knows, h.joint.mono (fun _ hp => hp.1), h.arc, h.agree⟩,
   fun ⟨hk, hj, ha, hg⟩ => ⟨hk, hj.mono (fun _ hp => ⟨hp, trivial⟩), ha, hg⟩⟩

theorem ktx_cabin (t s y) : ktx t y ∈ cabin ↔ ktx s y ∈ cabin :=
  Iff.rfl

namespace Outfit
variable (h : R.Outfit j a)
include h

theorem loop : R.loop.PairF .base 0 (R.localPair a) :=
  h.sheet.loop h.heat

theorem joint : Joint R.F.dom (R.localPair a) :=
  ⟨h.loop.bulk.joint.mono (fun _ hp => ⟨hp.2, hp.1⟩),
    (knobWide.mp h.knows).2.1⟩

theorem arc {z} (hz : R.F.paths z (fun _ => id)) :
    PathPair (fun t => R.localPair a (z t)) := by
  constructor
  · intro y hy
    have hy0 : ktx 0 (space y) ∈ cabin := (ktx_cabin _ (y 0) _).mpr (by rwa [HearWork.parts])
    let T : K → K := fun _ => y 0 * ftn / ftn
    have e : ∀ t, T t = y 0 := fun _ => mul_div_cancel_right₀ _ pm.ne'
    have A := h.loop.bulk.arc z T (.inr ⟨_, _, hz, rfl⟩) 0 High.zero _ hy0
    simpa only [e, add_zero, HearWork.parts] using A
  · rintro ⟨t, n⟩
    simpa only [id_eq, mul_div_cancel_right₀ t pm.ne'] using!
      h.knows.arc hz (t * ftn) n

theorem agree {y r} (hs : R.sync x y r) : Same (R.localPair a x) (R.localPair a y) := by
  refine ⟨fun z hz => ?_, h.knows.agree hs⟩
  have hz0 : ktx 0 (space z) ∈ cabin := (ktx_cabin _ (z 0) _).mpr (by rwa [HearWork.parts])
  have e := h.loop.bulk.eq x (z 0) y (z 0) (.inr ⟨rfl, _, hs⟩) 0 High.zero _ hz0
  simpa only [add_zero, HearWork.parts] using e

theorem yaw (hx : x ∈ R.F.dom) : Yaw (R.F.plan x).p (R.localPair a x) :=
  ⟨(R.valid.cabinOK h.loop.bulk x hx).yaw,
    ((R.seat hx).valid.knows_cabin_iff.mp (h.knows.knows _ hx)).2.2.1⟩

theorem scan (hx : x ∈ R.F.dom) (T) : Scan T (R.clockWidth x T) (R.localPair a x) :=
  ⟨(R.valid.cabinOK h.loop.bulk x hx).scan T,
    ((R.seat hx).valid.knows_cabin_iff.mp (h.knows.knows _ hx)).2.2.2 T⟩

end Outfit

theorem p_pos (hx : x ∈ R.F.dom) : 0 ≤ (R.F.plan x).p :=
  le_trans (by norm_num) (R.valid.family.plan _ hx).tier.1

theorem clock_low (hx : x ∈ R.F.dom) (T) : -life ≤ R.clockWidth x T := by
  let t := ftn * T
  have hs := (R.valid.family.plan _ hx).strip
  have h : Price 0 ((R.F.plan x).s.L t) :=
    ((Price.mon (3 * Jj)).of_le (hs.pos _).le (hs.bound _)).mono (by price [])
  have h' := price_iff_valZ.mp h
  rw [EReal.coe_zero] at h'
  exact neg_le_sub_iff_le_add.mpr (by
    have hL := EReal.toReal_nonneg h'
    price [hL, p_pos hx])

theorem clock_high (hx : x ∈ R.F.dom) (T) : R.clockWidth x T ≤ 0 :=
  (R.seat hx).valid.scanWidth_nonpos _

/-! ## Contributions in the presence of marks -/

/-- Cabin pair with prices, width queries, and motion regularity.
For use with marks present. -/
structure Indoor (R : Room X) (v : ℝ) (f : X → Pair) : Prop where
  wide : ∀ x ∈ R.F.dom, Wide cycle R.w (f x)
  cost : ∀ x ∈ R.F.dom, Cost v (f x)
  yaw : ∀ x ∈ R.F.dom, Yaw (R.F.plan x).p (f x)
  scan : ∀ x ∈ R.F.dom, ∀ T, Scan T (R.clockWidth x T) (f x)
  joint : Joint R.F.dom f
  arc {z} : R.F.paths z (fun _ => id) → PathPair (fun t => f (z t))
  agree {x y r} : R.sync x y r → Same (f x) (f y)

theorem Indoor.loop {f} (h : R.Indoor v f) (marks : R.N.marks ≠ none) :
    R.loop.PairF .base v f where
  bulk := {
    reg x := by
      by_cases hx : x ∈ R.F.dom
      · exact (h.wide x hx).bulk.reg.mono (fun _ hy => hy.1)
      · exact (RegularZ.const 0).congr (fun _ ⟨_, hy, _⟩ => (hx hy.2).elim)
    price x y hy := (h.cost x hy.2).bulk y hy.1
    joint := h.joint.bulk.mono (fun _ hy => ⟨hy.2, hy.1⟩)
    yaw x y hy := (h.yaw x hy.2).bulk y hy.1
    arc z T leg d hd y hy := by
      rcases leg with ⟨x, hx, rfl, ht, hw⟩ | ⟨t, g, hz, rfl⟩
      · have hc := (h.scan x hx (T 0)).bulk y ((ktx_cabin _ _ _).mpr hy)
        have hd' : High (R.clockWidth x (T 0)) d :=
          hd.mono ((clock_high hx _).trans (show 0 ≤ R.w by price [R.cash]))
        have hm : Set.MapsTo (fun t => T t + d) delta (disc (R.clockWidth x (T 0)) (T 0)) := by
          intro t ht'
          change High _ (T t + d - T 0)
          rw [add_sub_right_comm]
          exact High.add (((R.seat hx).valid.scan_disc _ _).mpr (hw t ht')) hd'
        exact hc (ht.add (Arc.const d)) hm
      · obtain rfl := R.rest marks hz
        exact (h.arc hz).bulk _ ((ktx_cabin _ _ _).mpr hy)
    eq x T x' T' hs d hd y hy := by
      have hym := (ktx_cabin (T + d) _ _).mpr hy
      rcases hs with ⟨rfl, hx, k, hk, rfl⟩ | ⟨rfl, _, hr⟩
      · rw [add_right_comm T _ d]
        exact ((h.wide x hx).bulk.per _ hym k hk).symm
      · exact (h.agree hr).1 hym
    probe := fun _ _ _ hp => hp.elim
  }
  screen := by
    refine R.valid.knows_iff.mp (knobWide.mpr ⟨?_, h.joint.screen, ?_, fun hs => (h.agree hs).2⟩)
    · exact fun x hx =>
        (R.seat hx).valid.knows_cabin_iff.mpr
          ⟨(h.wide x hx).screen, (h.cost x hx).screen, (h.yaw x hx).screen,
           fun T => (h.scan x hx T).screen⟩
    · intro z g hz t n
      obtain rfl := R.rest marks hz
      exact (h.arc hz).screen (t / ftn, n)

variable [Feedback] [RelayTheory]

def signalPair (R : Room X) (a : Songbook X) (κ : X → Signal) (x : X) : Pair :=
  impulse R.N (R.localPair a x) (κ x)

namespace State

variable (h : R.State j a) {κ : X → Signal} (c : Consent R.toScope R.N v κ)
include h

theorem ready (hx : x ∈ R.F.dom) : Ready R.N (R.localPair a x) := (h.inside hx).ready

theorem pathReady {z} (hz : R.F.paths z (fun _ => id)) :
    PathReady R.N (R.localPair a ∘ z) :=
  ⟨fun _ ht => h.ready (R.valid.family.mapsTo hz ht), h.arc hz⟩

include c

theorem impulse (hx : x ∈ R.F.dom) : Impulse R.N (R.localPair a x) (κ x) :=
  (console (h.ready hx)).output (c.tone _ hx)

theorem indoor : R.Indoor (v - postage) (R.signalPair a κ) where
  wide x hx := R.width ▸ (h.impulse c hx).wide
  cost x hx := (h.impulse c hx).cost (c.cost x hx)
  yaw _ hx := (h.impulse c hx).yaw (p_pos hx) (h.yaw hx)
  scan _ hx T :=
    (h.impulse c hx).scan (clock_low hx T) (clock_high hx T) (c.scan _ hx T) (h.scan hx T)
  joint := RelayTheory.joint_impulse (fun _ hx => h.ready hx) h.joint
    (fun x hx => ⟨c.tone x hx, c.cost x hx⟩) c.motion.lifts
  arc {z} hz := RelayTheory.path_impulse (χ := κ ∘ z) (h.pathReady hz)
    ⟨fun _ ht => c.tone _ (R.valid.family.mapsTo hz ht),
     ⟨v, fun _ ht => c.cost _ (R.valid.family.mapsTo hz ht)⟩, c.motion.arc hz⟩
  agree hs := by
    simp only [signalPair]
    rw [← c.agree hs]
    exact (console (h.ready (R.valid.sync hs).left)).impulse_congr
      (c.tone _ (R.valid.sync hs).left) (h.ready (R.valid.sync hs).right) (h.agree hs)

theorem signal_loop [WidthTheory] :
    R.loop.PairF .base (v - postage) (R.signalPair a κ) := by
  by_cases hm : R.N.marks = none
  · have e : R.signalPair a κ = fun _ => 0 := by
      funext x
      simp [signalPair, Kiosk.impulse, hm]
    rw [e]
    exact ⟨Reel.F.zero, Reel.F.zero⟩
  exact (h.indoor c).loop hm

theorem signal_short (hx : x ∈ R.F.dom) : ShortF 3.9 (R.signalPair a κ x).1 := by
  have hs : mon R.q.width ≤ 1 / 2 := by kgrow [R.worthy.width_lo]
  have he : (3 : K) + mon R.N.q.width ≤ 3.9 := le_trans (add_le_add le_rfl hs) (by norm_num)
  exact fun _ hy hz => (h.impulse c hx).short _ hy (he.trans hz)

end State

theorem scale_item (R : Room X) : R.Item (-(2 * life)) (fun x => scale (R.σ x)) where
  item := {
    price := fun _ hx => Coda.price_scale (R.d0 hx)
    lifts := by
      have ht : LiftsOn (fun x => Speed.triple (R.σ x)) R.F.dom := R.valid.speed.lifts
      simp only [scale, div_eq_mul_inv]
      exact ((LiftsOn.const _).mul ((LiftsOn.const _).add ht.fst)).mul (.const _)
    arc hz := by
      simp only [scale, div_eq_mul_inv]
      exact ((Arc.const _).mul ((Arc.const _).add
        (Speed.arc_iff.mp (R.valid.speed.arc hz)).1)).mul (.const _)
  }
  agree hs := by rw [scale, scale, (R.valid.sync hs).rel.d0]

theorem sheet_of_neat {u : X → Burden}
    (hn : ∀ x ∈ R.F.dom, NeatB ftn (u x))
    (hf : R.Full j v (fun x => (u x).1)) (hk : R.Knows v (fun x => (u x).2)) :
    R.Sheet j v u where
  lyric := {
    field := by rw [pitch_zero]; exact hf
    symm := by rw [field_shell]; exact fun _ hx => (hn _ hx).symm
    invt := by rw [field_shell]; exact fun _ hx => (hn _ hx).invt
  }
  knows := hk
  even := fun _ hx => (hn _ hx).evenK

/-- Panel contribution. -/
def feedOf (R : Room X) (a : Songbook X) (κ : X → Signal) (x : X) : Burden :=
  feed R.N (R.σ x) (R.Q x) (a x).sound (κ x)

end Room

variable [Feedback]

def Booth.residual (B : Booth) (a : Act) (p : WallTen) : Burden × WallTen :=
  (load B.N B.σ B.b.Q a.sound B.χ, Lab.mom B.σ a.sound.1 - p)

namespace Room

/-- Full residual. -/
def residual (R : Room X) (a : Songbook X) (p : X → WallTen) : Tune X :=
  fun x => (R.booth x).residual (a x) (p x)

/-- The state solves for momentum p. -/
structure Solves (R : Room X) (a : Songbook X) (p : X → WallTen) : Prop where
  van : ∀ x ∈ R.F.dom, SameB ftn (R.residual a p x).1 0
  mom : ∀ x ∈ R.F.dom, Lab.mom (R.σ x) (bookG a x) = p x

variable {R : Room X} {j v : ℝ} {x : X} {a : Songbook X} {p : X → WallTen}

theorem Solves.percussion (s : R.Solves a p) (hx : x ∈ R.F.dom) :
    brass (R.residual a p) x = 0 :=
  sub_eq_zero.mpr (s.mom x hx)

theorem solves (h : ∀ v, R.Score j v (R.residual a p)) :
    R.Solves a p :=
  ⟨fun _ hx => (Score.sep h hx).1, fun _ hx => sub_eq_zero.mp (Score.sep h hx).2⟩

namespace State
variable (h : R.State j a)
include h

theorem quiet (s : R.Solves a p) (hx : x ∈ R.F.dom) :
    Quiet R.N (R.σ x) (R.Q x) (a x).sound (R.χ x) :=
  ⟨h.inside hx, R.consent.tone _ hx, s.van _ hx⟩

variable [RelayTheory] [CollarTheory]

theorem ledger (hx : x ∈ R.F.dom) :
    Ledger R.N (R.σ x) (R.Q x) (a x).sound :=
  CollarTheory.ledger (h.inside hx)

theorem audit (hx : x ∈ R.F.dom) :
    Residual R.N (R.σ x) (R.Q x) (a x).sound (R.χ x) :=
  (h.ledger hx).residual (R.consent.tone _ hx)

theorem compatible (p) : R.Compatible a (R.residual a p) :=
  fun _ hx => (h.audit hx).aligned

variable [WidthTheory]

theorem feed_sheet {κ} (c : Consent R.toScope R.N v κ) :
    R.Sheet j (Coda.rate v) (R.feedOf a κ) := by
  have hl := h.signal_loop c
  apply sheet_of_neat (fun _ hx => ((h.ledger hx).residual (c.tone _ hx)).feed_neat)
  · exact ((Scope.FieldOK.of_item h.scope full R.scale_item).smul
      (h.scope.of_innerF hl.bulk (fun _ hx => h.signal_short c hx)) h.scope full).mono
        (by price [])
  · have hb : R.Bell (-(2 * life)) (fun x _ => scale (R.σ x)) :=
      ⟨.item R.scale_item.item, fun hs => funext (fun _ => R.scale_item.agree hs)⟩
    exact ((R.valid.knows_iff.mpr hl.screen).bell_smul hb R.valid).mono (by price [])

variable [WinderTheory]

theorem score (hp : R.Hymn 0 p) : R.Score j (-life) (R.residual a p) := by
  have hf := (h.feed_sheet R.consent).mono (w := -life) (by price [])
  refine ⟨h.heat, ?_, ?_, fun x hx => (h.audit hx).neat.evenK, ?_⟩
  · exact h.tones.add_lyric
      ((h.tones.res h.tollSong h.key h.tuned (q := R.D) (by price [R.dollars])
        (fun _ => by price [R.cash])).mono (by price [R.dollars]))
      (hf.lyric.raise h.scope full (by decide))
  · have hw := (R.valid.knows_iff.mpr h.wind.screen).mono (v' := -life) (by price [R.cash])
    exact hw.add hf.knows R.valid
  · exact hymn_sub ((h.tones.mom h.song R.toll_le).mono (by price [R.dollars]))
      (hp.mono (by price []))

end State
end Room

end Resident

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SolverForecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore.SolverResolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore.SolverPrelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ToneNotes

/-!
# The full nonlinear solution

ADS qscreen. We give the actual definitions of the nonlinear
solver. An individual solve only knows a `Strip`, not a whole
plan or any requested regularity price (or even band budget).

Then we set up its performance over families. We prove the
primary solution theorem: first solving without controls,
next checking calibration, then solving again with these
control potentials turned on. The reruns (another solve at
refined resolution) are analyzed at the end.

Thus we build `Portal`, `Solo`, `PortalTheory`, `SoloTheory`.

* `Seed`: the sparse data, including the regular filling input;
  controls still to be specified.
* `Stage`: family setup, with controls and possible orbit
  synchronization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open Kiosk

variable {X Rx : Type} [Reps X Rx]

variable [Tidy]

/-! ## The algorithms -/

def wallMass (s : Strip) (σ : Speed) (p : WallTen) : LabTen × (K → K) :=
  let g := regular s σ p
  Outer.J s σ (getQ (centerConn g)) g

local instance : Nonempty Reader := ⟨⟨0, 0, 0⟩⟩

def microphone (q : Pilot) : Reader := Classical.epsilon (Scout q)

def panelFor (q : Pilot) (M : Option Marks) : Panel := ⟨q, microphone q, M⟩

structure Seed where
  q : Pilot
  s : Strip
  σ : Speed
  p : WallTen

namespace Seed
variable (d : Seed)

def reg : LabTen := regular d.s d.σ d.p

def rate : K := getRate (centerConn d.reg)

def axes : KMat 3 3 := getQ (centerConn d.reg)

def adjusted (t : K) := lapse d.reg + ftn * d.q.mass * (wallMass d.s d.σ d.p).2 t

def lead : Baton := ⟨d.axes, d.rate, d.adjusted⟩

def booth (M : Option Marks) (χ : Signal) (z : Strip) : Booth :=
  ⟨z, 1, d.σ, d.lead, d.reg, panelFor d.q M, χ⟩

variable [Feedback]

def opening : Act :=
  let B := d.booth none 0 d.s
  B.resolve repair spring 12.5 B.start d.p

open Classical in
def soloAlg (M : Option Marks) (χ : Signal) : Act :=
  if χ = 0 then d.opening
  else (d.booth M χ d.s).resolve repair 12.5 13 d.opening d.p

-- Keep execution internals behind a definitional-equality boundary.

opaque primary : {f // f = soloAlg} := ⟨_, rfl⟩
def solo := primary.1
theorem solo_def : solo = soloAlg := primary.2

open Classical in
def rerunAlg (M : Option Marks) (χ : Signal) (z : Strip) (δp : WallTen) (δχ : Signal) : Act :=
  if δp = 0 ∧ δχ = 0 then d.solo M χ
  else (d.booth M (χ + δχ) z).resolve repair 13 14 (d.solo M χ) (d.p + δp)

opaque secondary : {f // f = rerunAlg} := ⟨_, rfl⟩
def rerun := secondary.1
theorem rerun_def : rerun = rerunAlg := secondary.2

def reading (μ : Marks) (χ : Signal) : Signal → K :=
  record (panelFor d.q (some μ)) (here d.axes (d.solo (some μ) χ).sound)

end Seed

@[instance_reducible] def makeSolo [Feedback] : Solo where
  reader := microphone
  lead q s σ p := Seed.lead ⟨q, s, σ, p⟩
  solo q s σ p := Seed.solo ⟨q, s, σ, p⟩
  rerun q s σ p := Seed.rerun ⟨q, s, σ, p⟩

@[instance_reducible] def makePortal [Feedback] : Portal where
  grow q s σ p M χ := (Seed.solo ⟨q, s, σ, p⟩ M χ).sound.1
  reading q s σ p := Seed.reading ⟨q, s, σ, p⟩
  wallJ s σ p := dDrive σ (wallMass s σ p).1

/-! ## Family setup -/

structure Duet (F : Family X) (σ : X → Speed) (p : X → WallTen)
    (χ : X → Signal) (x y : X) (r : Phase → Phase → Prop) : Prop where
  left : x ∈ F.dom
  right : y ∈ F.dom
  strip : F.strip x = F.strip y
  rel : Relation (σ x) (σ y) r
  agree : AgreeW r (p x) (p y)
  same : χ x = χ y

structure Stage (X : Type) [Reps X Rx] where
  q : Pilot
  F : Family X
  σ : X → Speed
  p : X → WallTen
  M : Option Marks
  χ : X → Signal
  sync : X → X → (Phase → Phase → Prop) → Prop
  duet {x y r} : sync x y r → Duet F σ p χ x y r
  busy : F.dom.Nonempty
  plan : UseGrow q F σ p M χ

namespace Stage
variable (S : Stage X)

def seed (x : X) : Seed := ⟨S.q, S.F.strip x, S.σ x, S.p x⟩

def G (x) := (S.seed x).reg
def b (x) := (S.seed x).lead
def Q (x) := (S.b x).Q
def ω (x) := (S.b x).omega
def L (x) := (S.b x).lapse
def A (x) := centerConn (S.G x)

abbrev scope : Scope X where
  F := S.F
  Q := S.Q
  w := S.q.width
  T := 1
  σ := S.σ
  sync := S.sync

abbrev k := S.F.k

abbrev event := lumen / 2 - PredMeter

variable {x y : X} {r : Phase → Phase → Prop} {j D : ℝ}

theorem enabled (hx : x ∈ S.F.dom) :
    Enabled S.q S.k (S.F.plan x) (S.σ x) (S.p x) S.M (S.χ x) :=
  S.plan.enabled _ hx

theorem ceiling : S.k ≤ (s 488 : ℝ) :=
  S.busy.elim fun _ hx => (S.enabled hx).ceiling

theorem lower : 1 ≤ S.k := by price [S.plan.valid.lower]

theorem worthy : S.q.Worthy :=
  S.busy.elim fun _ hx => (S.enabled hx).worthy

theorem budget : Budget S.k (s 500) := max_budget S.ceiling

theorem opened : UseOpen S.F event S.σ S.p where
  valid := S.plan.valid
  cold _ hx := (S.enabled hx).cold
  enough := by price [S.ceiling]
  speed := S.plan.speed.mono (by price [])
  face := S.plan.face
  signal _ hx := (S.enabled hx).signal

theorem axled (hx : x ∈ S.F.dom) : Axled S.k (S.A x) :=
  (S.enabled hx).axled

theorem axes (hx : x ∈ S.F.dom) :
    (S.Q x)ᵀ * S.Q x = 1 ∧ (S.Q x).det = 1 ∧ S.A x = S.ω x • (S.Q x).col 2 :=
  getQ_spec (S.axled hx).axial_ne

variable [TidyTheory] [FrameTheory]

theorem fill (hx : x ∈ S.F.dom) :
    RegularFill S.k event (S.F.plan x) (S.σ x) (S.p x) (S.G x) :=
  TidyTheory.fill (S.opened.eval _ hx)

theorem master : S.scope.Master (rich S.k) S.G where
  metric := (TidyTheory.family_metric S.opened).mono (by price [S.lower])
  vac _ hx := (S.fill hx).vac
  agree h :=
    let t := S.duet h
    (TidyTheory.orbit (S.opened.eval _ t.left) (S.opened.eval _ t.right)
      t.strip t.rel t.agree).1

theorem station : MovingFrame S.F S.G := S.opened.frame

theorem center (h : S.sync x y r) :
    S.A x = S.A y ∧ lapse (S.G x) = lapse (S.G y) := by
  have t := S.duet h
  have g := FrameTheory.agree (S.plan.valid.plan _ t.left) (S.plan.valid.plan _ t.right)
    (S.fill t.left).metric (S.fill t.right).metric (S.master.agree h) t.rel.nonempty
  exact ⟨g.1, g.2.1⟩

variable [ForecastTheory]

theorem orientation : S.F.Item 0 S.Q ∧ S.F.Item 0 S.ω :=
  ForecastTheory.family S.plan.valid S.station.conn (fun _ => S.axled)

theorem ref : Reference S.scope S.G S.ω where
  fast _ hx := (S.enabled hx).speed.mono (by price [S.lower])
  master := S.master
  centered _ hx := (S.fill hx).centered
  center := {
    agree := fun h => (S.center h).1
    item := { S.station.conn with
      price := fun _ hx =>
        (TidyTheory.response (S.enabled hx).toBaseDoor).conn.mono (by price []) } }
  lapse := {
    agree := fun h => congrArg (· - 1) (S.center h).2
    item := {
      lifts := S.station.lapse.lifts.sub (.const _)
      arc := fun g => (S.station.lapse.arc g).sub (.const _)
      price := fun _ hx =>
        (TidyTheory.response (S.enabled hx).toBaseDoor).lapse_diff.mono (by price []) } }
  var := ⟨S.orientation.2, fun h => congrArg getRate (S.center h).1⟩
  conn _ hx := (S.axes hx).2.2
  scale _ hx := ForecastTheory.exact_rate (S.axled hx)

/-- Validity of the scoped plan with any heat. -/
theorem valid (hj : Heat j) : S.scope.Valid j where
  family := S.plan.valid
  axes := S.orientation.1
  speed := S.plan.speed.mono (by price [])
  sync h :=
    let g := S.duet h
    ⟨g.left, g.right, g.strip, congrArg getQ (S.center h).1, g.rel⟩
  ceiling := S.ceiling
  width_lo := S.worthy.width_lo
  width_hi := S.worthy.width_hi
  buffer := le_refl 1
  buffer_price := Price.one.mono (by price [])
  heat := hj

  range x hx :=
    let a := S.axled hx
    ⟨S.plan.valid.plan _ hx, (S.enabled hx).cold, S.ceiling, ⟨(S.axes hx).1, (S.axes hx).2.1⟩,
     price_getQ (by norm_num) a.axial_ne a.first a.second,
     S.worthy.width_lo, S.worthy.width_hi, le_refl 1, Price.one.mono (by price []), hj⟩

/-- Wall input in the solver's family class. -/
theorem hymn : S.scope.Hymn 0 S.p where
  face := S.opened.face.mono (by price [])
  agree h := (S.duet h).agree
  deck _ hx := (S.enabled hx).signal.deck
  signal _ hx := (S.enabled hx).signal

variable [OuterTheory]

def bar (x) := (wallMass (S.F.strip x) (S.σ x) (S.p x)).2

theorem bar_bell : S.scope.Bell 0 S.bar :=
  (OuterTheory.starts (S.ref.base (S.valid ⟨le_rfl, by norm_num⟩))).bell

theorem scale : Price life (ftn * S.q.mass) := by zprice [S.worthy.mass]

theorem lap (hx : x ∈ S.F.dom) (t) :
    Price life (S.L x t - lapse (S.G x)) := by
  change Price _ (lapse (S.G x) + _ - _)
  rw [add_sub_cancel_left]
  exact (S.scale.mul (S.bar_bell.rings.price x hx t)).mono (by rw [add_zero])

theorem bell : S.scope.Bell 0 S.L where
  rings := Rings.add (Rings.item S.station.lapse)
    (((Rings.const S.scale).mul S.bar_bell.rings).mono (by price []))
  agree {x y _} h := by
    funext t
    change lapse (S.G x) + ftn * S.q.mass * S.bar x t = _
    rw [(S.center h).2, S.bar_bell.agree h]; rfl

end Stage

/-! ### Control widths -/

section
variable [HearReelTheory] {R : Range} {j : ℝ}

theorem clockSet (hr : R.Valid j) (T) :
    disc (life + scanWidth R.P T) (ftn * T) = timeDisc R.P (ftn * T) := by
  ext u
  have h := hr.scan_disc T (u / ftn)
  rw [mul_div_cancel₀ _ pm.ne'] at h
  rw [← h]
  change High _ (u - ftn * T) ↔ High _ (u / ftn - T)
  rw [show u - ftn * T = ftn * (u / ftn - T) by rw [mul_sub, mul_div_cancel₀ _ pm.ne']]
  constructor <;> intro g <;> zprice [g]

theorem tone_some {N : Panel} {P : Plan} {μ κ}
    (e : N.marks = some μ) (g : μ.Sync P κ) : Kiosk.Tone N κ :=
  ⟨g.lifts, g.periodic, fun f => by simp [e] at f, fun _ h t => by
    cases Option.some.inj (e.symm.trans h)
    exact (g.wide t).mono (fun _ a => Or.inr a)⟩

structure Plays (N : Panel) (P : Plan) (u : ℝ) (κ : Signal) : Prop where
  tone : Kiosk.Tone N κ
  cost : SigCost u κ
  scan (T) : SigScan N κ T (scanWidth P T)

namespace Plays
variable {N : Panel} {κ : Signal} {u : ℝ}

theorem absent {P : Plan} (e : N.marks = none) : Plays N P u 0 where
  tone := ⟨.const _, fun _ _ _ => rfl, fun _ => rfl, fun _ h => by simp [e] at h⟩
  cost _ := .zero
  scan _ := ⟨fun _ _ _ => .const _, fun _ h => by simp [e] at h⟩

theorem present {μ} (hr : R.Valid j) (e : N.marks = some μ) (g : μ.Sync R.P κ) (c : SigCost u κ)
    (ticks : ∀ t i, Hol (μ.ticks i) (timeDisc R.P t)) :
    Plays N R.P u κ where
  tone := tone_some e g
  cost := c
  scan T := by
    rw [SigScan, clockSet hr]
    exact ⟨(g.wide _).mono (fun _ h => Or.inl h), fun _ h => by
      cases Option.some.inj (e.symm.trans h)
      exact ticks _⟩

end Plays
end

namespace Stage

variable [TidyTheory] [FrameTheory] [ForecastTheory] [OuterTheory] [HearReelTheory]
variable (S : Stage X) {x : X} {D : ℝ}

abbrev panel := panelFor S.q S.M

theorem plays (hx : x ∈ S.F.dom) : Plays S.panel (S.F.plan x) PierceCost (S.χ x) := by
  have h := S.enabled hx
  cases e : S.M with
  | none => rw [h.absent e]; exact .absent e
  | some μ =>
    obtain ⟨a, b, c⟩ := h.present _ e
    exact .present ((S.valid ⟨le_rfl, by norm_num⟩).range _ hx) e b c
      (fun t i => ((a.ticks_sync i).wide t).mono (fun _ g => Or.inl g))

theorem consent : Consent S.scope S.panel PierceCost S.χ where
  tone _ hx := (S.plays hx).tone
  cost _ hx := (S.plays hx).cost
  scan _ hx := (S.plays hx).scan
  motion := S.plan.tone
  agree h := (S.duet h).same

/-- Full setup; can be formed at each band budget. -/
abbrev room (bd : Budget S.k D) : Room X where
  toScope := S.scope
  D := D
  G := S.G
  ω := S.ω
  L := S.L
  N := S.panel
  χ := S.χ
  valid := S.valid ⟨by norm_num, le_rfl⟩
  busy := S.busy
  budget := bd
  buffer := Price.one.mono (by price [S.lower, bd.low])
  ref := S.ref
  bell := S.bell
  lap _ := S.lap
  worthy := S.worthy
  width := rfl
  consent := S.consent
  rest := S.plan.rest

abbrev mute : Stage X :=
  { S with
    M := none
    χ := 0
    duet := fun h => { S.duet h with same := rfl }
    plan := {
      valid := S.plan.valid
      enabled := fun x hx => (S.plan.enabled x hx).unmarked
      speed := S.plan.speed
      face := S.plan.face
      rest := fun h => (h rfl).elim
      tone := ⟨.const _, fun _ _ => .const _⟩ } }

abbrev base (bd : Budget S.k D) := S.mute.room bd

theorem overture (bd : Budget S.k D) :
    (S.base bd).Overture := ⟨rfl, fun _ _ => rfl⟩

end Stage

variable [TidyTheory] [FrameTheory] [ForecastTheory] [OuterTheory] [HearReelTheory] [ScoutTheory]

variable [Feedback] [RelayTheory] [CollarTheory] [BraceTheory] [BridgeTheory]
  [BandTheory] [WinderTheory] [ToneTheory] [HearTheory] [HearMatchTheory]
  [BellTheory] [WidthTheory] [Tip.FixTheory] [Tip.EarTheory] [Tip.SongTheory]
variable [LinearTheory] [PaletteTheory] [PhasePaletteTheory]
  [ArcTheory] [KmanTheory] [Cal.ZoomTheory] [Collar.Theory]
  [Neck.NeckTheory] [Neck.ExpansionTheory] [AxK.Theory]
  [SS.EarOpsTheory] [SS.ToolsTheory]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

namespace Room
variable {R : Room X} {a : Songbook X} {j v : ℝ}

theorem State.cost (ha : R.State j a) {x} (hx : x ∈ R.F.dom) {κ}
    (g : Kiosk.Tone R.N κ)
    (z : SameB ftn (load R.N (R.σ x) (R.Q x) (a x).sound κ) 0)
    (s : SigCost v (R.χ x - κ)) :
    Coda.CostB (Coda.rate v) (load R.N (R.σ x) (R.Q x) (a x).sound (R.χ x)) := by
  have t := RelayTheory.tone_sub (R.consent.tone _ hx) g
  have h := (((ha.ledger hx).residual g).change t).trans (z.add (SameB.refl ..))
  rw [add_sub_cancel, zero_add] at h
  exact (Coda.Setup.cost_feed { ha.coda hx with tone := t, cost := s }).congr h.symm

theorem State.retake (ha : R.State j a) {p}
    (hp : R.Hymn 0 p) (hv : PierceCost ≤ v)
    (h : ∀ x ∈ R.F.dom, Coda.CostB (Coda.rate v) (R.residual a p x).1)
    (g : ∀ x ∈ R.F.dom, Price v (R.mom (bookG a) x - p x)) :
    R.Take j (Coda.rate v) p a := by
  refine ⟨ha, hp, ⟨by price [hv, R.cash], fun _ => by price [hv]⟩,
    (ha.score hp).reprice ?_ (fun x hx => costK_iff.mp (h x hx).screen)
      (fun x hx => (g x hx).mono (by price []))⟩
  intro x hx θ y hy
  have e : Price (Coda.rate v) (strings (R.residual a p) x θ y) :=
    (h x hx).bulk θ y (field_shell ▸ hy)
  zprice [e, rho_price hy.2.2]

/-- Primary-solution summary (over a given room). -/
structure Session (R : Room X) (a : Songbook X) (p : X → WallTen) : Prop where
  state : R.State 13 a
  solves : R.Solves a p
  beat : R.Beat a

end Room

namespace Stage

variable (S : Stage X) {x : X} {D : ℝ}

def opening : Songbook X := fun x => (S.seed x).opening
def solo : Songbook X := fun x => (S.seed x).solo S.M (S.χ x)

/-! ## Unforced solve -/

theorem begin (bd : Budget S.k D) :
    (S.base bd).Resolution 12.5 (S.base bd).initial S.p (S.base bd).start S.opening :=
  have o := S.overture bd
  (show (S.base bd).Take spring (S.base bd).initial S.p (S.base bd).start from
   ⟨o.state, S.hymn, ⟨le_rfl, fun e => (e rfl).elim⟩,
    o.score S.hymn (fun _ hx => (S.fill hx).mom)⟩).resolve
    strides (by unfold spring; norm_num) (by norm_num)

def Album (a : Songbook X) : Prop :=
  ∀ D (bd : Budget S.k D), (S.room bd).Session a S.p

theorem opening_album : S.mute.Album S.opening := fun _ bd =>
  let g := S.begin bd
  ⟨g.state.reheat ⟨by norm_num, by norm_num⟩ (by norm_num), g.solves,
    (S.overture bd).beat.turn g.osc⟩

variable {S} {a : Songbook X}

namespace Album
variable (h : S.Album a)
include h

theorem session : (S.room S.budget).Session a S.p := h _ _

theorem cast (hx : x ∈ S.F.dom) :
    Cast S.q S.k (S.F.plan x) (S.G x) (S.b x) (a x) :=
  let g := h.session.state
  { picture := {
      valid := g.scope.range x hx
      axes := rfl
      width := rfl
      lap := S.bell.rings.bell _ hx
      tilt := g.angle.rings.bell _ hx
      rate := g.beat.rings.bell _ hx
      full := g.field.eval g.scope full _ hx
      symm := (g.inside hx).fit.symm
      knows := g.knows.knows _ hx
      bands := fun _ bd => (h _ bd).state.bands _ hx }
    axes := rfl
    conn := S.ref.conn _ hx
    scale := S.ref.scale _ hx
    bassLine := fun _ bd => (h _ bd).beat.bassLine hx }

end Album

variable (S)

def pair (a : Songbook X) (x) := here (S.Q x) (a x).sound

theorem bare (hx : x ∈ S.F.dom) :
    SameB ftn (Kin.clean S.q (S.σ x).ν ftn (S.Q x)
      (bookG S.opening x) (knob S.opening x)) 0 :=
  (S.opening_album.session.state.ledger hx).load_off.symm.trans
    (S.opening_album.session.solves.van _ hx)

theorem scout : Scout S.q (microphone S.q) :=
  Classical.epsilon_spec (ScoutTheory.scout _ S.worthy)

/-! ## Calibration -/

structure Prediction (x : X) (μ : Marks) (c : Pair) : Prop where
  cal : Cal S.panel c
  forecast : ReadingForecast (S.F.plan x) (S.G x) μ (record S.panel c)
  cost : ∀ κ v, μ.Sync (S.F.plan x) κ → SigCost v κ →
    Price (v - (Design.c 122 : ℝ) * S.k) (record S.panel c κ)

theorem calibrate (hx : x ∈ S.F.dom) {μ} (hm : S.M = some μ) :
    S.Prediction x μ (S.pair S.opening x) := by
  have h := S.enabled hx
  rw [hm] at h
  have g := S.opening_album.session.state
  have t := ForecastTheory.calibrate h S.scout (S.opening_album.cast hx)
    (g.near hx) (g.inside hx) (S.bare hx)
  constructor <;> rw [panel, hm]
  exacts [t.1, t.2.1, t.2.2]

theorem cal (hx : x ∈ S.F.dom) : Cal S.panel (S.pair S.opening x) :=
  fun _ e => (S.calibrate hx e).cal _ e

theorem ready (bd : Budget S.k D) :
    (S.room bd).State 12.5 S.opening :=
  let h := (S.begin bd).state
  ⟨⟨h.heat, h.line, h.knows, h.even, h.angle, h.beat, h.bands⟩, h.tuned, h.fits, fun _ => S.cal⟩

theorem off_load (hx : x ∈ S.F.dom) :
    SameB ftn (load S.panel (S.σ x) (S.Q x) (S.opening x).sound 0) 0 :=
  ((S.ready S.budget).ledger hx).load_off.trans (S.bare hx)

/-! ## Primary solution -/

abbrev controlled := Coda.rate PierceCost

theorem play (bd : Budget S.k D) :
    (S.room bd).Resolution 13 controlled S.p S.opening S.solo := by
  have g := S.ready bd
  have h := S.opening_album.session.solves
  have e : ∀ x ∈ S.F.dom, (S.room bd).mom (bookG S.opening) x = S.p x := h.mom
  have t := g.retake S.hymn le_rfl (fun x hx =>
    g.cost hx (RelayTheory.tone_zero _) (S.off_load hx) (by rw [sub_zero]; exact (S.plays hx).cost))
    (fun x hx => by rw [e _ hx, sub_self]; exact .zero)
  apply t.override strides (by norm_num) (by norm_num)
  intro x hx
  rw [solo, Seed.solo_def, Seed.soloAlg]
  split
  next z =>
    refine Or.inr ⟨rfl, ?_, e _ hx⟩
    change SameB _ (load S.panel _ _ _ (S.χ x)) _
    rw [z]
    exact S.off_load hx
  exact Or.inl rfl

theorem album : S.Album S.solo := fun _ bd =>
  have b : (S.room bd).Beat S.opening :=
    let z := (S.opening_album _ bd).beat
    ⟨z.1, z.2⟩
  let g := S.play bd
  ⟨g.state, g.solves, b.turn (g.osc.mono (by price [(S.room bd).cash]))⟩

theorem played : (S.room S.budget).Session S.solo S.p := S.album.session

theorem recording_close (hx : x ∈ S.F.dom) {κ v}
    (g : Kiosk.Tone S.panel κ) (p : SigCost v κ) :
    Price (v + life)
      (record S.panel (S.pair S.solo x) κ - record S.panel (S.pair S.opening x) κ) :=
  ((console ((S.ready S.budget).inside hx).ready).stability g p
    (S.played.state.wide hx)
    (by price []) ((S.play S.budget).osc.local_cost hx)).1.mono (by price [])

theorem prediction (hx : x ∈ S.F.dom) {μ} (hm : S.M = some μ) :
    S.Prediction x μ (S.pair S.solo x) where
  cal := S.played.state.cal _ hx
  forecast := by
    obtain ⟨z, p, e, a⟩ := (S.calibrate hx hm).forecast.close
    exact ⟨z, p, e, fun _ g _ c =>
      ((S.recording_close hx (tone_some hm g) c).mono (by price [])).sub_trans (a _ g _ c)⟩
  cost κ v g c := by
    zprice [S.recording_close hx (tone_some hm g) (v := v) c,
      (S.calibrate hx hm).cost κ v g c, S.lower]

end Stage

/-! ## Output rules -/

namespace Room
variable {R : Room X} {j v : ℝ} {x : X} {a b : Songbook X}

theorem closed : shell gate 1 = fieldSet ftn := field_shell.symm

theorem covered : shell gate 1 ⊆ R.thru ftn := by
  obtain ⟨x, _⟩ := R.busy
  rw [closed]; exact HearWork.field_thru (R.range x) ftn

namespace State
variable (h : R.State j a)
include h

theorem joint_field : JointT (bookG a) R.F.dom (shell gate 1) :=
  (h.field.joint h.scope full).mono (fun _ g => ⟨g.1, g.2.1, covered g.2.2⟩)

theorem tracks : Tracks R.q R.F R.Q a where
  axes := R.valid.axes
  arc hx hc :=
    ⟨fun θ _ hy => h.field.arc h.scope full hx (fun _ => R.width.symm ▸ hc) θ _ (covered hy),
      fun T n => (h.arc hx).screen (T, n)⟩

theorem signal : R.F.Signal (rich R.k) (R.drive (bookG a)) := ⟨h.hymn.signal, h.hymn.face⟩

theorem orb {x y r} (t : R.sync x y r) : Act.Orb (a x) (a y) (R.σ x) (R.σ y) r :=
  ⟨fun _ _ g _ hy => h.field.agree h.scope full t g (covered hy),
    h.hymn.agree t, h.knows.agree t⟩

theorem radial (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ shell gate 1)
    (c : (R.F.strip x).Collar y) : FG.Radial (bookG a x θ) y := by
  have d : R.Line ftn j 0 0 (bookG a - R.G) := by
    simpa using h.tones.sub_line h.line (R.Gsong h.heat).line
  rw [closed] at hy
  have p := d.radial x hx θ y hy c
  have q := (R.ref.master.metric.ready _ hx).radialCollar θ y hy.2.2 c
  rw [FG.Radial, ← sub_add_sub_cancel (bookG a x θ) (R.G x θ), FG.RadialVar,
    Pi.add_apply, Matrix.add_mulVec]
  exact add_eq_zero_iff_eq_neg.mpr (p.trans (neg_eq_zero.mpr q).symm)

end State

theorem Osc.cost (o : R.Osc v a b) (h : R.State j a) (g : R.State j b)
    {u} (hu : u ≤ baseCost v) (hx : x ∈ R.F.dom) :
    (R.range x).Full j u ((a x).sound - (b x).sound).1 ∧
    (R.range x).Knows u ((a x).sound - (b x).sound).2 :=
  ⟨((h.field.sub g.field h.scope full).reprice h.scope full (o.field.mono hu)).eval
    h.scope full _ hx,
   ((h.knows.sub g.knows h.scope).reprice (fun _ p => (o.knob _ p).mono hu)).knows _ hx⟩

theorem Session.body {p} (h : R.Session a p) (hx : x ∈ R.F.dom) :
    BodyFill R.q R.k (R.F.plan x) (R.σ x) (p x) (bookG a x) where
  fit := (h.state.inside hx).fit
  radialCollar := h.state.radial hx
  clean := h.state.tuned _ hx
  eqn θ y hy := by
    have b : 0 < ftn * mon R.q.width := mul_pos pm (mon_pos _)
    have hr : gate ≤ rim R.N 1 := by
      change gate ≤ ftn * (3 + 1 * mon R.q.width) / 2
      unfold gate
      linarith only [b]
    have e : rim R.N 1 ≤ gate + 5 / 2 * ftn * mon R.q.width := by
      change ftn * (3 + 1 * mon R.q.width) / 2 ≤ _
      unfold gate
      linarith only [b]
    exact ((h.state.audit hx).outer θ y ⟨e.trans hy.1, hy.2⟩).symm.trans
      ((h.solves.van x hx).1 θ y ⟨(hr.trans e).trans hy.1, hy.2⟩)
  mom := h.solves.mom x hx
  drive := (h.state.signal.eval x hx).mono (by price [R.cash])

end Room

namespace Stage
variable (S : Stage X) {x y : X}

theorem off (e : S.χ x = 0) :
    S.solo x = (S.seed x).solo none 0 := by
  rw [solo, e, Seed.solo_def, Seed.soloAlg, Seed.soloAlg, ite_eq_left rfl, ite_eq_left rfl]

theorem opening_off :
    (S.seed x).solo none 0 = S.opening x := by
  rw [Seed.solo_def, Seed.soloAlg, ite_eq_left rfl, opening]

theorem recorded {μ} (h : S.M = some μ) :
    (S.seed x).reading μ (S.χ x) = record S.panel (S.pair S.solo x) := by
  rw [Seed.reading, panel, pair, solo, h]
  rfl

attribute [local instance] makePortal

theorem grown (hx : x ∈ S.F.dom) :
    Grown S.q S.k (S.F.plan x) (S.σ x) (S.p x) S.M (S.χ x) where
  fill := S.played.body hx
  approx := {
    wallJ_price := fun θ y =>
      ((S.room S.budget).started.drive.face.price x hx θ y).mono (by price [S.lower])
    accuracy := fun θ y => by
      rw [sub_sub]
      exact (S.played.beat.2 x hx θ y).mono (by price [(S.room S.budget).cash]) }
  off e := congrArg (fun c => c.sound.1) (S.off e)
  forecast μ h := by
    change ReadingForecast _ _ _ ((S.seed x).reading μ _)
    rw [S.recorded h]
    exact (S.prediction hx h).forecast

theorem recorded_orbit {μ r} (t : S.sync x y r) (e : S.M = some μ) :
    (S.seed x).reading μ (S.χ x) = (S.seed y).reading μ (S.χ y) := by
  rw [S.recorded e, S.recorded e]
  have h := S.played.state
  exact (console (h.ready (S.duet t).left)).record_congr (h.ready (S.duet t).right) (h.agree t)

theorem growth : Growth S.q S.F S.σ S.p S.M S.χ where
  joint := S.played.state.joint_field
  drive := S.played.state.signal.mono (by price [S.lower])
  readings {μ} hm {κ v} g p := by
    change S.F.Item _ (fun x => (S.seed x).reading μ (S.χ x) (κ x))
    simp only [S.recorded hm]
    have h := S.played.state
    refine ⟨fun x hx => (S.prediction hx hm).cost _ _ (p x hx).1 (p x hx).2,
      RelayTheory.joint_record (fun _ hx => h.ready hx) h.joint
        (fun x hx => ⟨tone_some hm (p x hx).1, (p x hx).2⟩) g.lifts, ?_⟩
    intro x f z
    obtain rfl := S.plan.rest (by simp [hm]) z
    have t := S.plan.valid.mapsTo z
    exact RelayTheory.arc_record (χ := κ ∘ x) (h.pathReady z)
      ⟨fun _ hz => tone_some hm (p _ (t hz)).1,
       ⟨_, fun _ hz => (p _ (t hz)).2⟩, g.arc z⟩

end Stage

/-!
# Refined palettes and reruns

After primary solution we can still refine the palette and the buffer.
This does not change the field; instead we obtain new solution
operators based at that field, on a larger domain of admissible forces
and boundary data.

* `Extension` records such a refinement.
* `Alter` records in addition changes of the controls and wall data,
  with a common price.

We carry out the rerun, i.e. third nonlinear solve with this
extended palette and the new data, and establish the claims
of `SoloTheory` in family setup.
-/

/-! ## Refining palettes -/

structure Extension (S : Stage X) (T : K) where
  Z : X → Plan
  plan : ({ S.F with plan := Z } : Family X).Valid
  cold (x) : x ∈ S.F.dom → (Z x).heat = none
  finer (x) : x ∈ S.F.dom → (Z x).Refines (S.F.plan x)
  strip {x y : X} {r} : S.sync x y r → (Z x).s = (Z y).s
  buffer : 1 ≤ T
  cost : Price (-(s 488 : ℝ)) T

section
variable {S : Stage X} {T : K} {x y : X} {j v : ℝ}

namespace Extension

variable (E : Extension S T)

abbrev F : Family X := { S.F with plan := E.Z }

abbrev scope := { S.scope with F := E.F, T := T }

theorem valid (hj : Heat j) : E.scope.Valid j :=
  let g := S.valid hj
  { g with
    family := E.plan
    range := fun x hx =>
      { g.range x hx with
        plan := E.plan.plan _ hx, cold := E.cold _ hx,
        buffer := E.buffer, buffer_price := E.cost }
    axes := { g.axes with }
    speed := { g.speed with }
    sync := fun t => { g.sync t with strip := E.strip t }
    buffer := E.buffer
    buffer_price := E.cost }

theorem adapt : S.scope.Adapt E.scope id where
  mapsTo := fun _ h => h
  lifts := .id
  paths h := h
  sync h := h
  k := le_rfl
  width := le_rfl
  buffer :=
    have b : 0 < T := lt_of_lt_of_le zero_lt_one E.buffer
    Price.one.of_le (one_div_nonneg.mpr b.le) ((div_le_one b).mpr E.buffer)
  axes _ := rfl
  plan h := E.finer _ h

theorem metric : E.F.Metric S.σ (rich S.k) S.G :=
  let g := S.ref.master.metric
  let h x hx := (g.eval x hx).refine (S.plan.valid.plan _ hx) (E.plan.plan _ hx) (E.finer _ hx)
  ⟨fun x hx => (h x hx).ready,
    fun i => { g.bulk i with bulk := fun x hx => (h x hx).bulk i }⟩

theorem ref : Reference E.scope S.G S.ω :=
  { S.ref with
    master := { S.ref.master with metric := E.metric }
    lapse := S.ref.lapse.item_adapt E.adapt
    center := S.ref.center.item_adapt E.adapt
    var := S.ref.var.item_adapt E.adapt }

theorem warm : Heat 13 := by constructor <;> norm_num

theorem hymn : E.scope.Hymn 0 S.p :=
  ⟨S.hymn.face_adapt (S.valid warm) (E.valid warm) E.adapt, S.hymn.signal⟩

theorem disc_sub (hx : x ∈ S.F.dom) (t) :
    timeDisc (E.Z x) t ⊆ timeDisc (S.F.plan x) t := by
  have h := E.finer _ hx
  have n : (E.Z x).s.L t ≠ 0 := ((E.plan.plan _ hx).strip.pos t).ne'
  intro u g
  change High (E.Z x).p _ at g
  rw [h.tier] at g
  change High _ _
  simpa [← mul_div_assoc, n] using (g.mul_price (h.strip t))

theorem consent : Consent E.scope S.panel PierceCost S.χ :=
  { S.consent with
    motion := { S.consent.motion with }
    scan := fun x hx t => by
      have h := S.consent.scan x hx t
      erw [SigScan, clockSet ((S.valid warm).range _ hx)] at h
      erw [SigScan, clockSet ((E.valid warm).range _ hx)]
      exact ⟨h.1.mono (E.disc_sub hx _), fun _ a i => (h.2 _ a i).mono (E.disc_sub hx _)⟩ }

abbrev room : Room X :=
  { S.room S.budget with
    toScope := E.scope
    valid := E.valid ⟨by norm_num, le_rfl⟩
    buffer := E.cost.mono (show -((s 500 : ℝ) / 10) ≤ _ by price [])
    ref := E.ref
    bell := S.bell.bell_adapt (S.valid warm) (E.valid warm) E.adapt
    consent := E.consent }

theorem state : E.room.State 13 S.solo :=
  let h := S.played.state
  let a := h.scope
  let b := E.valid warm
  { h with
    line :=
      { h.line with
        field := h.line.field.adapt a b full E.adapt le_rfl
        radial := fun x hx θ y hy g =>
          h.line.radial x hx θ y hy (g.mono (E.plan.plan _ hx).strip (E.finer _ hx).strip) }
    knows := h.knows.knows_adapt a b E.adapt
    angle := h.angle.bell_adapt a b E.adapt
    beat := h.beat.bell_adapt a b E.adapt }

theorem solves : E.room.Solves S.solo S.p := { S.played.solves with }

/-! ## Linear solve in refined palette -/

attribute [local instance] makeSolo

theorem respond (hx : x ∈ S.F.dom) (hj : 13 ≤ j) (lt : j < 15)
    {f : Burden} (hn : NeatB ftn f)
    (ha : Kiosk.Compatible (S.σ x) (S.Q x) (S.solo x).sound f)
    (hf : (E.scope.range x).Full j v f.1) (hk : (E.scope.range x).Knows v f.2) :
    ∃ h, Screen.Servo S.q S.M (E.scope.range x) (v - 10 * life)
      (S.σ x) (S.χ x) (S.solo x).sound f h := by
  have g := E.state.reheat ⟨by linarith, lt.le⟩ hj
  obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    g.respond E.solves strides lt hx hn ha hf hk
  exact ⟨h, h1, h2, h3, h4, h5, h6, h7⟩

end Extension

/-! ## Rerunning with changes -/

structure Alter (S : Stage X) extends Extension S 1 where
  v : ℝ
  δp : X → WallTen
  δχ : X → Signal
  change (x : X) : x ∈ S.F.dom → Change S.k v (S.F.plan x) (Z x) S.M (δp x) (δχ x)
  tone : UseTone S.F δχ
  same {x y : X} {r} : S.sync x y r → δχ x = δχ y
  face : toExtension.F.Face v δp
  agree {x y : X} {r} : S.sync x y r → AgreeW r (δp x) (δp y)

namespace Alter
variable (A : Alter S)

theorem high : PierceCost ≤ A.v :=
  S.busy.elim fun x hx => by price [(A.change x hx).size]

theorem delta : A.scope.Hymn A.v A.δp where
  signal _ h := (A.change _ h).signal.signal
  deck _ h := (A.change _ h).signal.signal.deck
  face := A.face
  agree h := A.agree h

theorem total : A.scope.Hymn 0 (S.p + A.δp) :=
  hymn_add A.hymn (A.delta.mono (by price [A.high]))

theorem plays (hx : x ∈ S.F.dom) : Plays S.panel (A.Z x) A.v (A.δχ x) := by
  have h := A.change x hx
  cases e : S.M with
  | none => rw [h.absent e]; exact .absent e
  | some μ =>
    obtain ⟨a, b⟩ := h.present _ e
    have g := ((S.enabled hx).present _ e).1
    exact .present ((A.valid Extension.warm).range x hx) e a b fun t i =>
      ((g.ticks_sync i).wide _).mono fun _ h => Or.inl (A.disc_sub hx t h)

theorem control : Consent A.scope S.panel PierceCost (S.χ + A.δχ) :=
  let h := A.consent
  { tone := fun _ hx => RelayTheory.tone_add (h.tone _ hx) (A.plays hx).tone
    cost := fun _ hx t => (h.cost _ hx t).add (((A.plays hx).cost t).mono A.high)
    scan := fun _ hx t =>
      ⟨(h.scan _ hx t).1.add ((A.plays hx).scan t).1, (h.scan _ hx t).2⟩
    agree := fun g => congrArg₂ (· + ·) (h.agree g) (A.same g)
    motion := ⟨h.motion.lifts.add A.tone.lifts,
      fun g t => (h.motion.arc g t).add (A.tone.arc g t)⟩ }

abbrev hall : Room X := { A.room with χ := S.χ + A.δχ, consent := A.control }

theorem before : A.hall.State 13 S.solo :=
  let h := A.state
  ⟨{ h.toOutfit with }, h.tuned, h.fits, h.cal⟩

theorem ready : A.hall.Take 13 (Coda.rate A.v) (S.p + A.δp) S.solo := by
  apply A.before.retake A.total A.high
  · intro x hx
    apply A.before.cost hx (A.consent.tone _ hx) (A.solves.van _ hx)
    change SigCost A.v (S.χ x + A.δχ x - S.χ x)
    rw [add_sub_cancel_left]
    exact (A.plays hx).cost
  · intro x hx
    change Price _ (mom (A.room.σ x) (bookG S.solo x) - (S.p x + A.δp x))
    rw [A.solves.mom x hx, ← sub_sub, sub_self, zero_sub]
    exact (show Price _ (A.δp x) from A.face.price x hx).neg

def rerun : Songbook X :=
  fun x => (S.seed x).rerun S.M (S.χ x) (A.Z x).s (A.δp x) (A.δχ x)

theorem run :
    A.hall.Resolution 14 (Coda.rate A.v) (S.p + A.δp) S.solo A.rerun := by
  apply A.ready.override strides (by norm_num) (by norm_num)
  intro x hx
  rw [rerun, Seed.rerun_def, Seed.rerunAlg]
  split
  next z =>
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · change SameB _ (load _ _ _ _ (S.χ x + A.δχ x)) _
      rw [z.2, add_zero]
      exact A.solves.van _ hx
    · rw [Pi.add_apply, z.1, add_zero]
      exact A.solves.mom _ hx
  exact Or.inl rfl

theorem tracks : Tracks S.q S.F S.Q A.rerun :=
  ⟨S.orientation.1, A.run.state.tracks.arc⟩

theorem signal :
    A.F.Signal 0 (fun x => Lab.drive (S.σ x) (A.rerun x).sound.1) :=
  A.run.state.signal.mono A.hall.rich_pos.le

attribute [local instance] makeSolo

theorem reran (hx : x ∈ S.F.dom) :
    Reran S.q S.k A.v (A.Z x) (S.σ x) (S.p x + A.δp x) S.M (S.χ x + A.δχ x)
      (S.Q x) (S.solo x) (A.rerun x) :=
  let h := A.run.state
  let c := A.run.osc.cost h (A.before.reheat h.heat (by norm_num))
    (u := A.v - s 818) (by price []) hx
  ⟨h.quiet A.run.solves hx, fun θ y hy => h.det hx θ y (Room.closed ▸ hy),
    A.run.solves.mom x hx, h.radial hx, A.signal.eval x hx, c.1, c.2⟩

end Alter
end

/-! ## Stage builders -/

namespace Setup

variable {F : Family X} {q : Pilot} {k v : ℝ} {P Z : Plan} {M : Option Marks}

section
variable {σ : X → Speed} {p δp : X → WallTen} {χ δχ : X → Signal}

def family (h : UseGrow q F σ p M χ) (b : F.dom.Nonempty) : Stage X :=
  ⟨q, F, σ, p, M, χ, fun _ _ _ => False, fun g => g.elim, b, h⟩

def alter (h : UseGrow q F σ p M χ) (b : F.dom.Nonempty)
    (d : UseChange F v Z M δp δχ) : Alter (family h b) where
  Z _ := Z
  plan :=
    have z : Z.Valid F.k := b.elim fun x hx => (d.change x hx).valid
    ⟨h.valid.lower, fun _ _ => z, z.strip.joint _, h.valid.mapsTo, fun e => by
      rw [d.rest e]; exact z.strip.slide⟩
  cold _ hx := (d.change _ hx).cold
  finer _ hx := (d.change _ hx).refines
  strip _ := rfl
  buffer := le_rfl
  cost := Price.one.mono (by price [])
  v := v
  δp := δp
  δχ := δχ
  change := d.change
  tone := d.tone
  same e := e.elim
  face := d.face
  agree e := e.elim
end

section
variable {σ : Speed} {p δp : WallTen} {χ δχ : Signal}

abbrev one (h : Enabled q k P σ p M χ) : Stage Unit :=
  family h.single ⟨(), trivial⟩

theorem lift (d : Change k v P Z M δp δχ) : Lifts δχ := by
  cases M with
  | none => rw [d.absent rfl]; exact LiftsOn.const 0
  | some μ => exact (d.present μ rfl).1.lifts

def vary (h : Enabled q k P σ p M χ) (d : Change k v P Z M δp δχ) :
    Alter (one h) :=
  alter h.single ⟨(), trivial⟩ (v := v) (Z := Z)
    (δp := fun _ => δp) (δχ := fun _ => δχ)
    ⟨fun _ _ => d, fun t => t.elim, UseTone.single (lift d),
      Family.face_singleton.mpr ⟨d.signal.face, d.signal.price⟩⟩
end

/-! ### Empty family domain -/

structure Empty (F : Family X) : Prop where
  nope {x} : x ∈ F.dom → False
  none {x f} : F.paths x f → False

theorem empty (h : F.Valid) (b : ¬ F.dom.Nonempty) : Empty F :=
  ⟨fun hx => b ⟨_, hx⟩, fun g => b ⟨_, h.mapsTo g zero_mem_delta⟩⟩

namespace Empty
variable (e : Empty F)
include e

theorem item {A B : Type} [Prices A] [Arcs A] [Reps A B] [Zero A] {a : X → A} :
    F.Item v a :=
  ⟨fun _ g => (e.nope g).elim, (LiftsOn.const 0).congr (fun _ g => (e.nope g).elim),
    fun g => (e.none g).elim⟩

theorem face {w : X → WallTen} : F.Face v w := fun _ =>
  ⟨fun _ g => (e.nope g).elim, fun _ g => (e.nope g).elim,
    (LiftsOn.const 0).congr (fun _ g => (e.nope g.1).elim), fun g => (e.none g).elim⟩

theorem replace : Empty { F with plan := fun _ => Z } := { e with }

theorem tracks {Q a} : Tracks q F Q a :=
  ⟨e.item, fun g => (e.none g).elim⟩

attribute [local instance] makePortal

theorem growth {σ p χ} : Growth q F σ p M χ where
  joint := (LiftsOn.const 0).congr (fun _ g => (e.nope g.1).elim)
  drive := ⟨fun _ g => (e.nope g).elim, e.face⟩
  readings _ _ _ _ _ := e.item

end Empty

/-! ### Orbit agreement as a two-point family -/

section
variable {A B R T : Type} [Reps A R] [Reps B T]
open Ultra

theorem reads {t : Bool} {x : Hy Bool} (h : Reads t x) : Ev (x = t) := h

theorem lifts (f : Bool → A) : Lifts f :=
  ⟨fun x => rep (f x), fun _ _ _ h =>
    (.rep _ : Reads ..).congr ((reads h).mono fun e => by rw [e])⟩

theorem liftsOn {U : Set (Bool × A)} {f : Bool × A → B}
    (h : ∀ t, LiftsOn (fun a => f (t, a)) {a | (t, a) ∈ U}) : LiftsOn f U :=
  ⟨fun x => (h x.1).model x.2, fun _ ha _ hx =>
    ((h _).models ha hx.snd).congr ((reads hx.fst).mono fun e => by dsimp only; rw [e])⟩
end

def twin (k : ℝ) (ps : Bool → Plan) : Family Bool := ⟨k, ps, Set.univ, fun _ _ => False⟩

section
variable {ps : Bool → Plan} {σ : Bool → Speed} {p : Bool → WallTen} {χ : Signal}

theorem valid (h : ∀ x, (ps x).Valid k) : (twin k ps).Valid where
  lower := (h false).lower
  plan x _ := h x
  joint := ⟨liftsOn (fun x => (h x).strip.liftL.restrict _),
    liftsOn (fun x => (h x).strip.step.lifts.restrict _)⟩
  mapsTo g := g.elim
  slide g := g.elim

theorem face (h : ∀ x, (ps x).Face k (p x)) (cost : Price v p) :
    (twin k ps).Face v p := fun i =>
  ⟨fun x _ => h x i, fun x _ θ y => Cart.price_iff.mp (cost x θ y) i,
    liftsOn (fun x => (h x i).regular.liftsOn.mono (fun _ g => g.2)), fun g => g.elim⟩

theorem tone (h : Lifts χ) : UseTone (twin k ps) (fun _ => χ) :=
  ⟨liftsOn (fun _ => h.restrict _), fun g => g.elim⟩

theorem use (h : ∀ x, Enabled q k (ps x) (σ x) (p x) M χ) :
    UseGrow q (twin k ps) σ p M (fun _ => χ) where
  valid := valid (fun x => (h x).valid)
  enabled x _ := h x
  speed := ⟨fun x _ => (h x).speed, lifts σ, fun g => g.elim⟩
  face := face (fun x => (h x).face) (fun x => (h x).cost)
  rest _ g := g.elim
  tone := tone (h false).lifts
end

def pair {A : Type} (a b : A) : Bool → A
  | false => a
  | true => b

variable {P₂ Z₂ : Plan} {σ τ : Speed} {p p₂ δp δp₂ : WallTen}
    {χ δχ : Signal} {r : Phase → Phase → Prop}

def two (h : Enabled q k P σ p M χ) (h₂ : Enabled q k P₂ τ p₂ M χ)
    (es : P.s = P₂.s) (rel : Relation σ τ r) (ag : AgreeW r p p₂) : Stage Bool where
  q := q
  F := twin k (pair P P₂)
  σ := pair σ τ
  p := pair p p₂
  M := M
  χ _ := χ
  sync x y r' := x = false ∧ y = true ∧ r' = r
  duet := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨trivial, trivial, es, rel, ag, rfl⟩
  busy := ⟨false, trivial⟩
  plan := use (by rintro (_|_); exact h; exact h₂)

def both {h : Enabled q k P σ p M χ} {h₂ : Enabled q k P₂ τ p₂ M χ}
    {es : P.s = P₂.s} {rel : Relation σ τ r} {ag : AgreeW r p p₂}
    (d : Change k v P Z M δp δχ) (d₂ : Change k v P₂ Z₂ M δp₂ δχ)
    (ez : Z.s = Z₂.s) (ad : AgreeW r δp δp₂) :
    Alter (two h h₂ es rel ag) :=
  have b : ∀ x, Change k v (pair P P₂ x) (pair Z Z₂ x) M (pair δp δp₂ x) δχ := by
    rintro (_|_); exact d; exact d₂
  { Z := pair Z Z₂
    plan := valid (fun x => (b x).valid)
    cold := fun x _ => (b x).cold
    finer := fun x _ => (b x).refines
    strip := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ez
    buffer := le_rfl
    cost := Price.one.mono (by price [])
    v := v
    δp := pair δp δp₂
    δχ := fun _ => δχ
    change := fun x _ => b x
    tone := tone (lift d)
    same := fun _ => rfl
    face := face (fun x => (b x).signal.face) (fun x => (b x).signal.price)
    agree := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ad }

end Setup

/-! ## Exporting the main contracts -/

attribute [local instance] makePortal makeSolo

open Classical

private theorem Stage.portal_orbit (S : Stage X) {x y r} (t : S.sync x y r) :
    let a := fun z => Portal.grow S.q (S.F.strip z) (S.σ z) (S.p z) S.M (S.χ z)
    let f := fun μ z => reading S.q (S.F.strip z) (S.σ z) (S.p z) μ (S.χ z)
    AgreeT r (a x) (a y) (shell gate 1) ∧
    AgreeW r (drive (S.σ x) (a x)) (drive (S.σ y) (a y)) ∧
    ∀ μ, S.M = some μ → f μ x = f μ y :=
  let u := S.played.state.orb t
  ⟨u.agree, u.drive, fun _ => S.recorded_orbit t⟩

theorem portal : PortalTheory where
  grown h := (Setup.one h).grown (x := ()) trivial
  growth h :=
    if b : _ then (Setup.family h b).growth else (Setup.empty h.valid b).growth
  reading_linear q s σ p μ χ :=
    by
      change IsLinearMap K ((Seed.mk q s σ p).reading μ χ)
      unfold Seed.reading
      exact RelayTheory.record_linear _ _
  stable := ForecastTheory.stable
  orbit {_ _ _ _ _ _ _ _ _ _ r} h g es rel ag :=
    let S := Setup.two h g es rel ag
    have t : S.sync false true r := ⟨rfl, rfl, rfl⟩
    S.portal_orbit t

theorem Stage.soloed (S : Stage X) {x} (hx : x ∈ S.F.dom) :
    Soloed S.q S.k (S.F.plan x) (S.σ x) (S.p x) S.M (S.χ x) :=
  let r := S.room S.budget
  let g := S.play S.budget
  let h := g.state
  have c : Chorus.Setting r.toScope ftn 13 := ⟨r.strike h.heat, full⟩
  have w := c.weights h.field h.song.det
  { cast := S.album.cast hx
    quiet := h.quiet g.solves hx
    det := fun θ y hy => h.det hx θ y (Room.closed ▸ hy)
    inv := w.1.eval h.scope full _ hx
    vol := w.2.eval h.scope full _ hx
    off := S.off
    close := by
      let dist (a : Act) :=
        let d := (S.solo x).sound - a.sound
        (r.range x).Full 13 (100 * life) d.1 ∧ (r.range x).Knows (100 * life) d.2
      change dist ((S.seed x).solo none 0)
      rw [S.opening_off]
      exact g.osc.cost h ((S.ready S.budget).reheat h.heat (by norm_num))
        (u := 100 * life) (by price []) hx }

theorem soloThm : SoloTheory where
  grow_eq _ _ _ _ _ _ := rfl
  reading_eq _ _ _ _ _ _ := rfl
  soloed h := (Setup.one h).soloed (x := ()) trivial
  tracks h :=
    if b : _ then (Setup.family h b).played.state.tracks else (Setup.empty h.valid b).tracks
  axes_thin := ForecastTheory.axes_thin
  orb {_ _ _ _ _ _ _ _ _ _ r} h g es rel ag :=
    let S := Setup.two h g es rel ag
    have t : S.sync false true r := ⟨rfl, rfl, rfl⟩
    ⟨congrArg getQ (S.center t).1, S.played.state.orb t⟩
  reran h d := (Setup.vary h d).reran (x := ()) trivial
  rerun_zero q s σ p M χ z := by
    change (Seed.mk q s σ p).rerun _ _ _ _ _ = _
    rw [Seed.rerun_def, Seed.rerunAlg, ite_eq_left ⟨rfl, rfl⟩]; rfl
  tracks_rerun h d :=
    if b : _ then
      let A := Setup.alter h b d
      ⟨A.tracks, A.signal.face⟩
    else
      have e := Setup.empty h.valid b
      ⟨e.tracks, e.replace.face⟩
  orb_rerun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r} h g d d' es ez rel ag ad :=
    let S := Setup.two h g es rel ag
    have t : S.sync false true r := ⟨rfl, rfl, rfl⟩
    let A : Alter S := Setup.both d d' ez ad
    A.run.state.orb t
  servo {_ _ _ _ _ _ _ Z T _ _ _} h finer hj ht hv hn ha hf hk :=
    let E : Extension (Setup.one h) T :=
      ⟨fun _ => Z, Family.valid_singleton.mpr hv.plan, fun _ _ => hv.cold,
        fun _ _ => finer, fun _ => rfl, hv.buffer, hv.buffer_price⟩
    E.respond (x := ()) trivial hj ht hn ha hf hk

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Encore.makeSolo
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Encore.makePortal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Encore.portal
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Encore.soloThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

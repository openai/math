module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondERaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Film
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveClip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPlant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Data and operators for rendering a raw station

One 'factory' contains a raw background at fixed configuration,
perturbation of the settings to smooth settings, and cutoff choices.
Here we give the formulas, in particular constructing the `Script`
to which we'll apply the general rendering argument.

See Studio for notation (`W` the para wave, `R` the remainder, etc.).
See [V] G4–G5.
Here are key features:

* Work in interior Eulerian coordinates with an ambient torus metric.
  Use a clipped symbol, and also clip in defining the environment (channels).
  In a good trial, get agreement on the tube with the actual equations.
* For smooth-map estimates vary torus metric and environment inputs
  in product spaces. Real tags on settings are a convenience to this end;
  they're there so we can give a precise cusp prescription at actual trials,
  not to give derivatives in smooth settings parameters.
* A `Take` fixes the settings tag and metric; we can add `Wings`
  (remaining fields) to make e.g. a `Trial` for the high crossing argument.
  Outcomes like `Air` (on air, attached) include nonlinear solvability.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Cyl ER Torus Wave
open Source (Config)
open scoped ContDiff

/-- Frozen data with zero λ. -/
def dry (a : AuxF) (f : TenF) : Frozen where
  a := a
  lam := 0
  f := f

/-- Type of valid profiles ("lines" the actors can say). -/
abbrev Line : Type := Source.controlProfiles

/-- Schedule generating the full periodic cusp. -/
def Line.loop (p : Line) : Source.Schedule := fun _ => p.val

/-- Like for acceleration, give the constraint formula the whole wave slots
(only uses the lower slots). -/
abbrev CRaw := Data ℝ × (Slot IdS → ℝ)

abbrev CRaw.metric (v : CRaw) : Ten ℝ := Slot.lower v.2 none
abbrev CRaw.grad (v : CRaw) : Four (Ten ℝ) := fun i => Slot.lower v.2 (some i)

def constraint (v : CRaw) : X 4 :=
  Raw.C v.metric (invTen v.metric) v.grad v.1.a

/-- Path of data, with time singled out and space on a 3-torus. -/
abbrev SetPath := ℝ → X 3 → Data ℝ

/-- Script environment. A real index (used just for bookkeeping of
actual settings in the definition of the cusp) and a path encoding
data slots of base settings. -/
abbrev TrackIn := ℝ × SetPath

/-- Script environment and trial metric. -/
abbrev Point := TrackIn × Reel IdS

/-- Fixed choices. The settings vary towards the raw settings
along a sequence (in the sense of `SmoothMove`). No parametrized conclusion. -/
structure Factory where
  c : Config
  ready : c.Ready
  b : Background
  raw : b.Raw c
  /-- Families of settings (inner/outer), raw at zero; for the
  inner settings, variation is in the b field. -/
  par : ℝ → Side → Settings
  zero : par 0 = b.par
  setup (i) : Setup b.L b.H (par i)
  fixed (i) : par i .inner = { b.par .inner with b := (par i .inner).b }
  smooth {i} : i ≠ 0 → ∀ s, (par i s).RegBase ⊤ (Cyl.tube 1)
  index : ℋ ℝ
  cv : Cv index 0
  late : Ev (index ≠ 0)
  move : b.SmoothMove ↑(74*c.r/100 : ℕ) (par index)

  /-- Where metric cutoffs don't bite. -/
  U : Set (Ten ℝ)
  open_U : IsOpen U
  safe : MapsTo (b.g .inner) (Cyl.tube 1) U
  temporal {g} : g ∈ U → Temporal (unpack g)
  /-- Globally benign symbol; agree with Einstein while the metric is safe. -/
  Q : QSym IdS (Data ℝ)
  nice : Q.Nice
  good x : (Q.wp x).Good
  agree (p) {g} : g ∈ U → Q.Agrees qsym p g
  /-- Similarly, globally smooth version of the constraint operator on jets. -/
  C : CRaw → X 4
  cd : ContDiff ℝ ∞ C
  c_eq {v : CRaw} : v.metric ∈ U → C v = constraint v

attribute [instance] Factory.ready

namespace Factory
open scoped Source.Config
variable (F : Factory)

abbrev L := F.b.L
abbrev r := F.c.r
theorem pos : 0 < F.L := F.raw.good.geometry.geo.pos

abbrev drum := frameDrum F.L
abbrev settings (i : ℝ) := F.par i .inner
abbrev law (i : ℝ) := (F.settings i).repeated 0 F.L

/-- Encode base settings, using torus extension. -/
def envIn (i : ℝ) : TrackIn := (i, widen (F.settings i).base.data)

/-- Encode the raw metric, using Fourier space and torus extension. -/
def star : Reel IdS := encode (F.b.g .inner)

/-- Combine actual settings and a trial metric. -/
abbrev atIn (i : ℝ) (g : Reel IdS) : Point := (F.envIn i, g)

abbrev origin : Point := F.atIn 0 F.star

/-! ### Nonlinear wave formulas

Smoothly cut off. Agree on the interior for nearby metrics.
`viaAux`, `viaStress` give linear maps on suitable spaces.
`d` prefixes indicate variation, including both environment and metric.
-/

def viaAux (g : TenF) : SetPath :=
  widen (dry ((F.b.law .inner).ia g) 0).data

def viaStress (c : VecF) : SetPath :=
  widen (dry 0 ((F.b.law .inner).ic c)).data

def prelim (x : Point) : SetPath := x.1.2 + F.viaAux (decode x.2)

def cRaw (x : Point) : X 4 → CRaw :=
  merge (fun t y => (F.prelim x t y, (duo x.2 t).phys.slots y))

/-- Effective data. In two stages:

* `prelim`: add the auxiliary channel response to the input data;
* now form the constraint, and subtract a forcing via the channels
  that read the constraint.

A key point for regularity: the dependence on the metric is smoothing. -/
def env (x : Point) : SetPath :=
  F.prelim x - F.viaStress (F.C ∘ F.cRaw x)

def dEnv (x v : Point) : SetPath :=
  F.prelim v - F.viaStress (fun y => fderiv ℝ F.C (F.cRaw x y) (F.cRaw v y))

/-- RHS of the acceleration equation before final restriction
and extension. All-torus motion, using effective data and metric. -/
def accel (x : Point) : Reel IdS :=
  fun t => fcrPi (F.Q.act (F.env x t) (duo x.2 t))

def dAccel (x v : Point) : Reel IdS :=
  fun t => fcrPi (F.Q.dact (F.env x t) (duo x.2 t) (F.dEnv x v t) (duo v.2 t))

/-- Local linearized wave coefficients for the *frozen* data. -/
def coeff (x : Point) : Track IdS :=
  fun t => F.Q.lin (F.env x t) (duo x.2 t)

abbrev wave (x : Point) : LinearEq IdS := merge (F.coeff x)

def dCoeff (x v : Point) : Track IdS :=
  fun t => F.Q.dlin (F.env x t) (duo x.2 t) (F.dEnv x v t) (duo v.2 t)

/-! ### Mark, slots, and cusp

Here `d` prefixes indicate a **formal** variation in the metric
(keeping the profile schedule fixed). Use the linear rate readout
and pinned slot variations, holding the frozen law fixed for the slot ODE.
We'll justify the use of these formulas; in particular, where we ultimately
need to compare augmented linearized solutions, the feedbacks wouldn't
contribute at the focus.
-/

/-- Actual law frozen at this trial. Determined by the settings
tag and metric (not by any arbitrary product-space data). -/
abbrev frozen (x : Point) : Frozen :=
  (F.law x.1.1).freeze (decode x.2)

/-- Mark the trial when possible. -/
def mark (g : Reel IdS) : Mark :=
  letI : Nonempty Mark := ⟨F.b.mark⟩
  Classical.epsilon (IsMark (tensor (decode g)) F.L)

/-- Rate readout: linearized rates. -/
def read (g h : Reel IdS) : Rates :=
  linRates (tensor (decode g)) F.L (F.mark g) (tensor (decode h))

/-- Slots based on actual settings, in particular not formed by
directly using the ambient clipped data expressions. -/
def slots (x : Point) :=
  Source.canonicalSlots F.c (F.frozen x) (decode x.2) F.L (F.mark x.2)

def dslots (x : Point) (h : Reel IdS) :=
  Source.dSlots F.c (F.frozen x) (decode x.2) F.L (F.mark x.2) (decode h)

/-- Position for forming a cusp: metric at focus, slots and rates. -/
abbrev Position := Ten ℝ × Source.Slots F.c × Rates

def focus (x : Point) (t : ℝ) := (F.slots x t).pose.event t

def place (x : Point) (t : ℝ) : F.Position :=
  (decode x.2 (F.focus x t), F.slots x t, (F.mark x.2).v)

def dfocus (x : Point) (h : Reel IdS) (t : ℝ) :=
  fderiv ℝ (fun s : Source.Slots F.c => s.pose.event t) (F.slots x t) (F.dslots x h t)

def dplace (x : Point) (h : Reel IdS) (t : ℝ) : F.Position :=
  let y := F.focus x t
  (decode h y + fderiv ℝ (decode x.2) y (F.dfocus x h t),
    F.dslots x h t, F.read x.2 h)

def shape (q : Source.Schedule) (y : X 4) (z : F.Position) :=
  Source.cusp z.1 z.2.1 z.2.2 F.L q (y 0) (z.2.1.pose.back (X.tail y))

/-- Cusp in lab coordinates (its singular behavior is designed
at the focus). -/
def note (x : Point) (q : Source.Schedule) : TenF :=
  fun y => F.shape q y (F.place x (y 0))

def dnote (x : Point) (q : Source.Schedule) (h : Reel IdS) : TenF :=
  fun y => fderiv ℝ (F.shape q y) (F.place x (y 0)) (F.dplace x h (y 0))

/-! ### Studio and script -/

/-- Smooth kick that makes the high seam invertible at the raw wave.
(The condition is verified later.) -/
def pitch : {N // F.drum.Correction (ι := IdS) N} :=
  letI : Nonempty {N // F.drum.Correction (ι := IdS) N} := ⟨⟨0, F.drum.nullCorrection⟩⟩
  Classical.epsilon fun N => Function.Bijective (F.drum.A (F.wave F.origin) N.val (F.r+1))

abbrev band := frameBand F.pos F.pitch.property

theorem pitch_bij (h : ∃ N, F.drum.Correction N ∧
    Function.Bijective (F.drum.A (F.wave F.origin) N (F.r+1))) :
    Function.Bijective (F.drum.A (F.wave F.origin) F.band.N (F.r+1)) := by
  obtain ⟨N, hn, h⟩ := h
  exact Classical.epsilon_spec
    (p := fun N : {N // F.drum.Correction (ι := IdS) N} =>
      Function.Bijective (F.drum.A (F.wave F.origin) N.val (F.r+1)))
    ⟨⟨N, hn⟩, h⟩

/-- Solver and regularity setup (see Studio for the depths). -/
abbrev studio : Studio IdS := by
  refine {
    toBand := F.band
    k := 20 * F.c.W
    floor := 0.560 * F.r
    ctrl := 0.563 * F.r
    strong := 0.568 * F.r
    render := 0.571 * F.r
    extra := 0.574 * F.r
    raw := 0.577 * F.r
    high := F.r + 1
    top := F.r + 9000
    long := ?_
    room := ?_
    control := ?_
    ctrl_le := ?_
    gain := ?_
    render_le := ?_
    before := ?_
    raw_le := ?_
    endgame := ?_ }
  all_goals budget F.c [] [r]

/-! More depths:
* prev: spacetime regularity before rendering; wall: after one derivative.
* bg: space regularity for raw input, even with time derivatives.
* body: below-critical space regularity, e.g. for the cusp.
* endReg: spacetime regularity after rendering.
* shell: still subcritical; PS (cusp wave residual) itself
  will meanwhile be studied through highPS, way above critical. -/

abbrev prev := (74*F.c.r/100 : ℕ)
abbrev wall := F.prev - 1
abbrev bg := 73 * F.c.r / 100
abbrev body := 9 * F.c.r / 10
abbrev endReg := 8 * F.c.r / 10
abbrev shell : ℝ := 0.95 * F.r
abbrev highPS : ℝ := F.r + 12000

/-- Time depth in X. -/
abbrev t := F.studio.k + 1

abbrev Bg := reel (ι := IdS) F.L F.t F.bg

/-- Room for environment paths. -/
abbrev back (k : ℕ) (s : ℝ) :=
  (Room.full ℝ).prod (fields (Data ℝ) F.L k s)

abbrev Z := F.back F.t F.bg

/-- Remainder R of the equation in the form W g = R.
Includes correction for the kick; `cut` discards exterior information. -/
def rem (x : Point) : Reel IdS :=
  F.band.load (F.coeff x) x.2 (F.accel x)

def drem (x v : Point) : Reel IdS :=
  F.band.load (F.coeff x) v.2 (F.dAccel x v - F.band.osc (F.dCoeff x v) x.2)

/-- Remainder D in the linearized equation. Includes the effect of
varying the coefficient in the paradifferential part. -/
def err (x : Point) (h : Reel IdS) : Reel IdS :=
  F.drem x (0, h) + F.band.cut (F.band.osc (F.dCoeff x (0, h)) x.2)

def score (x : Point) : Score F.studio Rates Line where
  a := F.wave x
  R := F.rem x
  D := F.err x
  read := F.read x.2
  S p := encode (F.note x p.loop)

def dS (x : Point) (p : Line) (h : Reel IdS) : Reel IdS :=
  encode (F.dnote x p.loop h)

/-- Instance of the abstract nonlinear rendering problem. -/
def script : Script F.studio Rates Line TrackIn where
  atPoint := F.score
  da := F.dCoeff
  dR := F.drem

theorem score_coeff (x : Point) : (F.score x).aPath = F.coeff x := rfl

/-- Arithmetic on the depths of a factory. -/
scoped macro &"bill " f:term:max " [" hs:term,* "]" : tactic =>
  `(tactic| budget (Factory.c $f) [$hs,*]
      [studio, r, prev, wall, bg, body, endReg, t, shell, highPS] via_enat)

scoped macro &"bill " f:term:max : tactic => `(tactic| bill $f [])

/-! ### Assembling factory choices -/

open Filter Topology

/-- Arrange a perturbing sequence as a family with real tags
that converge (allow modifying it off an eventual set). -/
private theorem stream {A : Type} (a : A) {p : ℋ A} {P : A → Prop} (hp : Ev (P p)) :
    ∃ (f : ℝ → A) (i : ℋ ℝ),
      f 0 = a ∧ (∀ j ≠ 0, P (f j)) ∧ Cv i 0 ∧ Ev (i ≠ 0) ∧ Ev (f i = p) := by
  classical
  have e : Ev (∃ x : {x // P x}, x.val = p) := hp.mono fun h => ⟨⟨_, h⟩, rfl⟩
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp e
  obtain ⟨i, hi, hi_pos, hc⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let f := Function.extend i (fun n => @q ⟨n⟩) (fun _ => @q ⟨0⟩)
  refine ⟨Function.update (fun j => (f j).val) 0 a, i Cur.n, Function.update_self ..,
    fun j hj => ?_, hc.comp follows_n, Ev.all (hi_pos _).ne', ?_⟩
  · rw [Function.update_of_ne hj]; exact (f j).property
  · evt [hq]
    rw [Function.update_of_ne (hi_pos Cur.n).ne']
    simpa only [f, hi.injective.extend_apply] using hq

private theorem move_congr {b : Background} {r : ℕ∞} {p p' : ℋ (Side → Settings)}
    (h : b.SmoothMove r p) (e : Ev (p' = p)) : b.SmoothMove r p' where
  setup := by evt [e, h.setup] with e h; rwa [e]
  smooth := by evt [e, h.smooth] with e h; rwa [e]
  fixed := by evt [e, h.fixed] with e h; rwa [e]
  margin := by
    obtain ⟨δ, hδ, m⟩ := h.margin
    refine ⟨δ, hδ, ?_⟩
    evt [e, m]
    rwa [e]
  cv_b s x y hx hy :=
    (h.cv_b s x y hx hy).congr (by evt [e]; rw [e]) .rfl
  cv_f s x y hx hy :=
    (h.cv_f s x y hx hy).congr (by evt [e]; rw [e]) .rfl

private theorem constraint_reg (v : CRaw) (h : Temporal (unpack v.metric)) :
    CAt ⊤ constraint v := by
  let j (w : CRaw) := Inp.mk w.metric w.grad 0 w.1
  have cj : ContDiff ℝ ∞ j := by
    rw [contDiff_pi]
    rintro (_ | _ | _ | _) <;>
      simp only [j, Inp.mk, CRaw.metric, CRaw.grad, Slot.lower] <;> fun_prop
  have hj : (j v).Good := Inp.good_of_temporal h
  exact (Inp.localC_cAt hj.1).comp v cj.contDiffAt

/-- Fix the factory data given a raw background. -/
theorem produce {c : Config} [c.Ready] {b : Background} (h : b.Raw c) :
    ∃ F : Factory, F.c = c ∧ F.b = b := by
  -- Smooth the settings and tag them with converging real indices.
  obtain ⟨p, hm⟩ := h.good.smoothMove h.reg
  have hi : Ev (p .inner = {b.par .inner with b := (p .inner).b}) := by
    evt [hm.fixed, hm.setup] with hf hs
    simpa only [hs.inner.f, ← h.good.setup.inner.f] using hf .inner
  obtain ⟨par, i, h0, hrest, hcv, hl, e⟩ := stream b.par (p := p)
    (P := fun q => Setup b.L b.H q ∧ q .inner = {b.par .inner with b := (q .inner).b} ∧
      ∀ s, (q s).RegBase ⊤ (Cyl.tube 1)) (hm.setup.and (hi.and hm.smooth))

  -- Cut off around the compact range.
  let K := b.g .inner '' Cyl.tube 1
  have hc : IsCompact K := (PeriodCompact.tube h.good.pos 1).image (h.good.periodic .inner)
    (h.metric _).continuousOn
  let V := {z : Ten ℝ | Temporal (unpack z)}
  have ho : IsOpen V :=
    isOpen_iff_mem_nhds.mpr fun _ hz => temporal_eventually hz
  have hs : K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.good.geometry.geo.good.good .inner x hx).eventually_temporal.self_of_nhds
  obtain ⟨Q, hn, hg, U, hu, hK, hQ⟩ := exists_clip hc (fun _ hz => hs hz)
  obtain ⟨χ, hcd, _, ht, hχ⟩ := Wave.clip_cutoff hc ho hs
  exact ⟨{
    c := c
    ready := inferInstance
    b := b
    raw := h
    par := par
    zero := h0
    setup := fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · rw [h0]; exact h.good.setup
      · exact (hrest _ hj).1
    fixed := fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · rw [h0]
      · exact (hrest _ hj).2.1
    smooth := fun hj => (hrest _ hj).2.2
    index := i
    cv := hcv
    late := hl
    move := move_congr hm e
    U := U ∩ V ∩ interior {x | χ x = 1}
    open_U := (hu.inter ho).inter isOpen_interior
    safe := mapsTo_iff_image_subset.mpr (subset_inter (subset_inter hK hs) hχ)
    temporal := fun hz => hz.1.2
    Q := Q
    nice := hn
    good := hg
    agree := fun d _ hz => hQ d _ hz.1.1
    C := fun v => χ v.metric • constraint v
    cd :=
      have hp : ContDiff ℝ ∞ CRaw.metric := by unfold CRaw.metric Slot.lower; fun_prop
      contDiff_smul_of_tsupport (hcd.comp hp) fun v hv =>
        constraint_reg v (ht (tsupport_comp_subset_preimage χ hp.continuous hv))
    c_eq := fun {v} hv => by
      have he : v.metric ∈ {x | χ x = 1} := interior_subset hv.2
      rw [show χ v.metric = 1 from he, one_smul]
  }, rfl, rfl⟩

end Factory

/-! ### Stages

Index 0 corresponds to raw settings. Nonzero indices are used
for the fixed point and the actual station.
-/

/-- A particular choice of settings and trial metric. -/
structure Take (F : Factory) where
  i : ℝ
  g : Reel IdS

namespace Factory

abbrev first (F : Factory) : Take F := ⟨0, F.star⟩

end Factory

/-- Additional fields for packaging a background. -/
structure Wings where
  outer : TenF
  H : Side → Horizon

def Wings.wrap (w : Wings) (f : TenF) : Side → TenF
  | .inner => f
  | .outer => w.outer

namespace Take

variable {F : Factory} (a : Take F)

/-! These abbreviations specialize to the actual settings `a.i`
and metric `a.g`. In particular: `x` = point input to the script;
`lab` = synthesis in lab coordinates; `ice` = actual frozen data;
`d` = ambient-equation score; `wave` = associated linear coefficients. -/

abbrev x := F.atIn a.i a.g
abbrev lab := decode a.g
abbrev law := F.law a.i
abbrev mark := F.mark a.g
abbrev v := a.mark.v
abbrev ice := F.frozen a.x
abbrev slots := F.slots a.x
abbrev dslots := F.dslots a.x

abbrev d := F.score a.x
abbrev wave := F.wave a.x

def bg (w : Wings) : Background where
  L := F.L
  g := w.wrap a.lab
  mark := a.mark
  H := w.H
  par := F.par a.i

def trial (w : Wings) : Trial F.c where
  toCoreModel := (a.bg w).toCoreModel
  slots := a.slots
  frozen := a.ice
  wave := a.wave

def station (p : Line) (w : Wings) : Station F.c where
  toBackground := a.bg w
  profile := p.val
  slots := a.slots

/-- Low regularity hypotheses for the equation comparison. -/
structure Plays : Prop where
  low : F.studio.X₀.Has a.g
  safe : MapsTo a.lab (Cyl.tube 1) F.U

abbrev optic (w : Wings) :=
  StationOpt F.c.M F.c.α F.L (a.bg w).G w.H a.mark

/-- Trial geometry and damping. -/
structure Audition : Prop where
  work : F.studio.X.Has a.g
  safe : MapsTo a.lab (Cyl.tube 1) F.U
  wing : ∃ w, a.optic w
  rates : |a.v.s - (F.r + 1/2)| < 1/10
  red : a.ice.Red a.lab F.L a.v.κ F.r

/-- Good trials to render: high seam also invertible with our fixed kick. -/
structure Zone : Prop extends a.Audition where
  inverse : Function.Bijective (F.drum.A a.wave F.band.N (F.r+1))

/-- Fixed point, with smooth settings. -/
structure Cut (p : Line) : Prop extends a.Zone where
  fresh : a.i ≠ 0
  fixed : a.g = a.d.phi p

/-- Result after attachment. -/
structure Air (p : Line) (w : Wings) : Prop extends a.Cut p where
  good : (a.bg w).Good F.c
  post : (a.bg w).Post
  enhanced : (a.bg w).Enhanced

/-- Convergence of takes in the ambient space. -/
structure Con (z : ℋ (Take F)) (a : Take F) : Prop where
  env : F.Z.Con (F.envIn z.i) (F.envIn a.i)
  work : F.studio.X.Con z.g a.g

end Take

def Factory.zone (F : Factory) (i : ℝ) (g : Reel IdS) :=
  (⟨i, g⟩ : Take F).Zone

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
